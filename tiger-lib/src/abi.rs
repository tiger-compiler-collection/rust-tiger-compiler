//! The ABI layer: the runtime functions as compiled code calls them, on
//! objects in native memory, and the entry that runs a compiled program
//! (`RUNTIME_SPEC.md` §2).  It is plain Rust, outside the proofs, and part
//! of the trusted base.  It is for 64-bit hosts (`W = 64`); SPIM needs a
//! runtime of its own.
//!
//! Each export `tiger_lib_<f>` reads its arguments, calls the verified
//! function, and then places the new object and keeps the room left, or
//! ends the program as the `Stop` says.  The layout of objects:
//!
//! - a string: its length as an `i64`, then its characters; a null pointer
//!   (`nil`) reads as the empty string;
//! - a record: a word for each field, and at least one word;
//! - an array: its length, then a word for each element.
//!
//! Objects are word-aligned.  A string literal is a constant that the
//! emitter makes with the same layout.  New objects come from an arena of
//! twice the cap, reserved once.  The room counts a string's length word
//! and its characters, but not the padding after them, which is shorter
//! than the length word; so the arena never fills up before the room runs
//! out.  The arena does not move and is not freed while the program runs,
//! so the pointers into it stay valid.
//!
//! The runtime's state (`Io`, the room and the arena) belongs to the
//! thread that starts it with `start` or `run`.  A Tiger program runs on
//! one thread, and tests can run programs on several threads at once.
//!
//! How a program ends:
//!
//! - a fault (`tiger_lib_fault`, or a fault of a runtime function) or no
//!   room: flush standard output, write a message to standard error, and
//!   exit with code 1;
//! - `exit(i)`: flush, and exit with code `i as i32`; the OS keeps only
//!   part of it (`RUNTIME_SPEC.md` §6);
//! - `main` returns: flush, and exit with code 0 (`run`).
//!
//! An internal error, such as a call when no runtime is running, a full
//! arena or an unknown fault code, is a bug in the compiler or in this
//! layer: it writes a message and aborts.
//!
//! With the feature `entry`, the crate also exports C's `main`.  It runs
//! `tiger_main` with the cap `tiger_heap_cap`, both from the compiled
//! module.  This is a feature so that the Rust programs that link the
//! crate, such as its tests, keep their own `main`.
use std::alloc::{Layout, alloc_zeroed, dealloc};
use std::cell::RefCell;
use std::fmt;
use std::io::Write;
use std::process;
use std::ptr;
use std::slice;

use tiger_opt::sem::{Fault, Width};

use crate::alloc::{alloc_record, init_array, init_array_ptr};
use crate::contract::Stop;
use crate::io::{self, Io};
use crate::string;

/// The width of integers and pointers.
const W: Width = Width::W64;

/// The bytes of a word.
const WORD: usize = 8;

// ===== faults ===============================================================

/// The faults by their code, the argument of `tiger_lib_fault`: the order
/// of their declaration in `sem::Fault`, as the emitter numbers them.
pub const FAULTS: [Fault; 7] = [
    Fault::DivByZero,
    Fault::Overflow,
    Fault::Nil,
    Fault::Bounds,
    Fault::ChrRange,
    Fault::SubstringRange,
    Fault::NegativeSize,
];

/// The message for a program that ends with the fault `f`.
pub fn fault_message(f: Fault) -> &'static str {
    match f {
        Fault::DivByZero => "division by zero",
        Fault::Overflow => "integer overflow",
        Fault::Nil => "field of nil",
        Fault::Bounds => "array index out of bounds",
        Fault::ChrRange => "chr: character code out of range",
        Fault::SubstringRange => "substring: range outside the string",
        Fault::NegativeSize => "array of negative size",
    }
}

/// The message for a program that runs out of room.
pub const OUT_OF_MEMORY: &str = "out of memory";

/// End the program with an error: write `tiger: <msg>` to standard error,
/// and exit with code 1.
fn fail(msg: &str) -> ! {
    let _ = writeln!(std::io::stderr(), "tiger: {msg}");
    process::exit(1)
}

/// A bug in the compiler or in this layer: write the message and abort.
fn internal(msg: &str) -> ! {
    let _ = writeln!(std::io::stderr(), "tiger: internal error: {msg}");
    process::abort()
}

fn no_runtime() -> ! {
    internal("no runtime is running on this thread")
}

// ===== the arena ============================================================

/// Where new objects go: `size` bytes from `base`, of which the first
/// `used` are taken.
struct Arena {
    base: *mut u8,
    size: usize,
    used: usize,
}

impl Arena {
    /// Reserve `size` bytes, zeroed and word-aligned.  The OS provides the
    /// pages when they are first touched.
    fn reserve(size: usize) -> Option<Arena> {
        let layout = Layout::from_size_align(size.max(WORD), WORD).ok()?;
        // SAFETY: the size is not zero.
        let base = unsafe { alloc_zeroed(layout) };
        let size = layout.size();
        (!base.is_null()).then_some(Arena {
            base,
            size,
            used: 0,
        })
    }

    /// The next `bytes` bytes, rounded up to a word.
    fn take(&mut self, bytes: usize) -> *mut u8 {
        match bytes.checked_next_multiple_of(WORD) {
            Some(n) if n <= self.size - self.used => {
                // SAFETY: within the reservation.
                let p = unsafe { self.base.add(self.used) };
                self.used += n;
                p
            }
            _ => internal("the arena is full before the room"),
        }
    }
}

impl Drop for Arena {
    fn drop(&mut self) {
        let layout = Layout::from_size_align(self.size, WORD).unwrap();
        // SAFETY: `reserve` allocated `base` with this layout.
        unsafe { dealloc(self.base, layout) };
    }
}

// ===== the runtime ==========================================================

/// The state of a running program.
struct Runtime {
    io: Io,
    /// The bytes left under the cap.
    room: u64,
    arena: Arena,
}

thread_local! {
    static RUNTIME: RefCell<Option<Runtime>> = const { RefCell::new(None) };
}

impl Runtime {
    /// Keep the room left, and place the new string `s`.
    fn string(&mut self, (s, room): (Vec<u8>, u64)) -> *mut u8 {
        self.room = room;
        let p = self.arena.take(WORD + s.len());
        // SAFETY: `p` has room for the length word and the characters.
        unsafe {
            p.cast::<i64>().write(s.len() as i64);
            ptr::copy_nonoverlapping(s.as_ptr(), p.add(WORD), s.len());
        }
        p
    }

    /// Keep the room left, and take a block of `words` words.
    fn block(&mut self, room: u64, words: usize) -> *mut u8 {
        self.room = room;
        self.arena.take(words.saturating_mul(WORD))
    }
}

/// Run `f` on the runtime of this thread, and end the program if it
/// stops.
fn with_runtime<T>(f: impl FnOnce(&mut Runtime) -> Result<T, Stop>) -> T {
    let r = RUNTIME.with_borrow_mut(|rt| match rt {
        Some(rt) => f(rt),
        None => no_runtime(),
    });
    match r {
        Ok(v) => v,
        Err(s) => end(s),
    }
}

/// End the program as `s` says.  The runtime is taken off the thread
/// first, so that nothing borrows it while the process exits.
fn end(s: Stop) -> ! {
    let Some(mut rt) = RUNTIME.with_borrow_mut(Option::take) else {
        no_runtime()
    };
    rt.io.sync();
    match s {
        Stop::Exit(i) => process::exit(i as i32),
        Stop::Fault(f) => fail(fault_message(f)),
        Stop::OutOfMemory => fail(OUT_OF_MEMORY),
    }
}

/// Why a runtime does not start.
#[derive(Debug, PartialEq, Eq)]
pub enum StartError {
    /// The cap is negative.
    Cap(i64),
    /// The arena for this cap cannot be reserved.
    Reserve(i64),
    /// A runtime is running on this thread already.
    Running,
}

impl fmt::Display for StartError {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        match self {
            StartError::Cap(c) => write!(f, "the heap's cap {c} is negative"),
            StartError::Reserve(c) => {
                write!(f, "cannot reserve memory for a heap of {c} bytes")
            }
            StartError::Running => write!(f, "a runtime is running already"),
        }
    }
}

impl std::error::Error for StartError {}

/// Start a runtime on this thread for a program with a cap of `cap`
/// bytes, which reads and writes through `io`.
pub fn start(cap: i64, io: Io) -> Result<(), StartError> {
    let room = u64::try_from(cap).map_err(|_| StartError::Cap(cap))?;
    // 2 * room < 2^64, since room < 2^63
    let size = usize::try_from(2 * room).map_err(|_| StartError::Reserve(cap));
    RUNTIME.with_borrow_mut(|rt| {
        if rt.is_some() {
            return Err(StartError::Running);
        }
        let arena = Arena::reserve(size?).ok_or(StartError::Reserve(cap))?;
        *rt = Some(Runtime { io, room, arena });
        Ok(())
    })
}

/// Stop the runtime of this thread after the program's `main` returns:
/// flush standard output and free the arena.  This returns the `Io`, so
/// that a test can read the output kept in memory.
pub fn finish() -> Io {
    let Some(Runtime { mut io, .. }) = RUNTIME.with_borrow_mut(Option::take)
    else {
        no_runtime()
    };
    io.sync();
    io
}

/// Run the compiled main `main` with a cap of `cap` bytes on standard
/// output and input, and end the process: with code 0 when `main` returns,
/// or as the program ends otherwise.  If the runtime does not start, the
/// process exits with code 1 before `main` runs.
///
/// # Safety
///
/// `main` is the main of a compiled Tiger program, which calls the runtime
/// as the ABI says.
pub unsafe fn run(cap: i64, main: unsafe extern "C" fn()) -> ! {
    if let Err(e) = start(cap, Io::std()) {
        fail(&e.to_string());
    }
    // SAFETY: the caller's.
    unsafe { main() };
    finish();
    process::exit(0)
}

// ===== objects ==============================================================

/// The characters of the string at `p`; `nil` is the empty string.
///
/// # Safety
///
/// `p` is null, or it points to a string: its length as an aligned `i64`,
/// then that many bytes, which do not change while the slice lives.
unsafe fn chars<'a>(p: *const u8) -> &'a [u8] {
    if p.is_null() {
        return &[];
    }
    // SAFETY: the caller's.
    let n = unsafe { p.cast::<i64>().read() };
    let Ok(n) = usize::try_from(n) else {
        internal("a string of negative length")
    };
    // SAFETY: the caller's.
    unsafe { slice::from_raw_parts(p.add(WORD), n) }
}

/// Write an array of `n` copies of `v` at `p`: its length, then the
/// copies.
///
/// # Safety
///
/// `p` is word-aligned, with room for `n + 1` words.
unsafe fn fill<T: Copy>(p: *mut u8, n: usize, v: T) {
    const { assert!(size_of::<T>() == WORD) };
    // SAFETY: the caller's.
    unsafe {
        p.cast::<i64>().write(n as i64);
        let elems = p.add(WORD).cast::<T>();
        for k in 0..n {
            elems.add(k).write(v);
        }
    }
}

// ===== the exports ==========================================================
//
// In each export that takes strings, each string argument is null, or it
// points to a string object that does not change during the call: a
// literal, or a string that the runtime made.

/// `print(s)`.
///
/// # Safety
///
/// `s` is a string (above).
#[unsafe(no_mangle)]
pub unsafe extern "C" fn tiger_lib_print(s: *const u8) {
    // SAFETY: the caller's.
    let s = unsafe { chars(s) };
    with_runtime(|rt| {
        io::print(&mut rt.io, s);
        Ok(())
    })
}

/// `flush()`.
#[unsafe(no_mangle)]
pub extern "C" fn tiger_lib_flush() {
    with_runtime(|rt| {
        io::flush(&mut rt.io);
        Ok(())
    })
}

/// `getchar()`.
#[unsafe(no_mangle)]
pub extern "C" fn tiger_lib_getchar() -> *mut u8 {
    with_runtime(|rt| {
        let r = io::getchar(&mut rt.io, rt.room, W)?;
        Ok(rt.string(r))
    })
}

/// `exit(i)`.
#[unsafe(no_mangle)]
pub extern "C" fn tiger_lib_exit(i: i64) -> ! {
    end(io::exit(i))
}

/// `ord(s)`.
///
/// # Safety
///
/// `s` is a string (above).
#[unsafe(no_mangle)]
pub unsafe extern "C" fn tiger_lib_ord(s: *const u8) -> i64 {
    // SAFETY: the caller's.
    string::ord(unsafe { chars(s) })
}

/// `chr(i)`.
#[unsafe(no_mangle)]
pub extern "C" fn tiger_lib_chr(i: i64) -> *mut u8 {
    with_runtime(|rt| {
        let r = string::chr(i, rt.room, W)?;
        Ok(rt.string(r))
    })
}

/// `size(s)`.
///
/// # Safety
///
/// `s` is a string (above).
#[unsafe(no_mangle)]
pub unsafe extern "C" fn tiger_lib_size(s: *const u8) -> i64 {
    // SAFETY: the caller's.
    string::size(unsafe { chars(s) }, W)
}

/// `substring(s, i, n)`.
///
/// # Safety
///
/// `s` is a string (above).
#[unsafe(no_mangle)]
pub unsafe extern "C" fn tiger_lib_substring(
    s: *const u8,
    i: i64,
    n: i64,
) -> *mut u8 {
    // SAFETY: the caller's.
    let s = unsafe { chars(s) };
    with_runtime(|rt| {
        let r = string::substring(s, i, n, rt.room, W)?;
        Ok(rt.string(r))
    })
}

/// `concat(a, b)`.
///
/// # Safety
///
/// `a` and `b` are strings (above).
#[unsafe(no_mangle)]
pub unsafe extern "C" fn tiger_lib_concat(
    a: *const u8,
    b: *const u8,
) -> *mut u8 {
    // SAFETY: the caller's.
    let (a, b) = unsafe { (chars(a), chars(b)) };
    with_runtime(|rt| {
        let r = string::concat(a, b, rt.room, W)?;
        Ok(rt.string(r))
    })
}

/// `not(i)`.
#[unsafe(no_mangle)]
pub extern "C" fn tiger_lib_not(i: i64) -> i64 {
    string::not(i)
}

/// `a = b` on strings: `1` or `0`.
///
/// # Safety
///
/// `a` and `b` are strings (above).
#[unsafe(no_mangle)]
pub unsafe extern "C" fn tiger_lib_string_eq(
    a: *const u8,
    b: *const u8,
) -> i64 {
    // SAFETY: the caller's.
    let (a, b) = unsafe { (chars(a), chars(b)) };
    string::string_eq(a, b)
}

/// The order of strings: `-1`, `0` or `1`.
///
/// # Safety
///
/// `a` and `b` are strings (above).
#[unsafe(no_mangle)]
pub unsafe extern "C" fn tiger_lib_string_cmp(
    a: *const u8,
    b: *const u8,
) -> i64 {
    // SAFETY: the caller's.
    let (a, b) = unsafe { (chars(a), chars(b)) };
    string::string_cmp(a, b)
}

/// A new record of `n` fields, which the caller then writes.
#[unsafe(no_mangle)]
pub extern "C" fn tiger_lib_alloc_record(n: i64) -> *mut u8 {
    with_runtime(|rt| {
        let room = alloc_record(n, rt.room, W)?;
        // n >= 0 once alloc_record returns
        Ok(rt.block(room, (n as usize).max(1)))
    })
}

/// A new array of `n` copies of the integer `v`.
#[unsafe(no_mangle)]
pub extern "C" fn tiger_lib_init_array(n: i64, v: i64) -> *mut u8 {
    with_runtime(|rt| {
        let room = init_array(n, rt.room, W)?;
        let p = rt.block(room, n as usize + 1);
        // SAFETY: the block has n + 1 words.
        unsafe { fill(p, n as usize, v) };
        Ok(p)
    })
}

/// A new array of `n` copies of the pointer `v`.
#[allow(
    clippy::not_unsafe_ptr_arg_deref,
    reason = "`v` is stored in the array, never read through"
)]
#[unsafe(no_mangle)]
pub extern "C" fn tiger_lib_init_array_ptr(n: i64, v: *mut u8) -> *mut u8 {
    with_runtime(|rt| {
        let room = init_array_ptr(n, rt.room, W)?;
        let p = rt.block(room, n as usize + 1);
        // SAFETY: the block has n + 1 words.
        unsafe { fill(p, n as usize, v) };
        Ok(p)
    })
}

/// The error handler: end the program with the fault of code `code`
/// (`FAULTS`).
#[unsafe(no_mangle)]
pub extern "C" fn tiger_lib_fault(code: i32) -> ! {
    match usize::try_from(code).ok().and_then(|k| FAULTS.get(k)) {
        Some(&f) => end(Stop::Fault(f)),
        None => internal(&format!("unknown fault code {code}")),
    }
}

// ===== the entry ============================================================

#[cfg(feature = "entry")]
mod entry {
    use std::ffi::{c_char, c_int};

    unsafe extern "C" {
        /// The cap of the heap in bytes, from the compiled module.
        safe static tiger_heap_cap: i64;
        /// The compiled main.
        fn tiger_main();
    }

    /// C's `main`: run the compiled program.
    #[unsafe(no_mangle)]
    extern "C" fn main(_: c_int, _: *const *const c_char) -> c_int {
        // SAFETY: `tiger_main` is the main of the compiled program.
        unsafe { super::run(tiger_heap_cap, tiger_main) }
    }
}
