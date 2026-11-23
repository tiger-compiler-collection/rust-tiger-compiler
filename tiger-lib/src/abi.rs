//! The ABI layer: the runtime functions as compiled code calls them, on
//! objects in native memory, and the entry that runs a compiled program
//! (`RUNTIME_SPEC.md` §2).  It is plain Rust, outside the proofs, and part
//! of the trusted base, like the platform's backend below it ([`sys`]).
//! It serves both word sizes: a word, and a Tiger integer, is an [`Int`],
//! `i64` on a 64-bit host and `i32` on MIPS32 (SPIM).
//!
//! Each export `tiger_lib_<f>` reads its arguments, calls the verified
//! function, and then places the new object and keeps the room left, or
//! ends the program as the `Stop` says.  The layout of objects:
//!
//! - a string: its length as an `Int`, then its characters; a null pointer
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
//! The runtime's state (`Io`, the room and the arena) is in the platform's
//! slot: one for each thread on a host, so that tests can run programs on
//! several threads at once, and one global on SPIM.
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
//! layer: it writes a message and aborts.  The messages are built without
//! `core::fmt`, which would make the runtime on SPIM much larger.
//!
//! With the feature `entry`, the crate also exports the program's entry:
//! C's `main` on a host; on SPIM, `tiger_lib_start`, which `main` in
//! `spim/sys.s` calls.  It runs `tiger_main` with the cap `tiger_heap_cap`,
//! both from the compiled module.  This is a feature so that the Rust
//! programs that link the crate, such as its tests, keep their own `main`.
#![allow(
    clippy::unnecessary_cast,
    reason = "`Int` is `i64` on a 64-bit host, and `i32` on MIPS32"
)]

use core::{fmt, ptr, slice};

use rust_alloc::vec::Vec;
use tiger_opt::sem::{Fault, Width};

use crate::alloc::{alloc_record, init_array, init_array_ptr};
use crate::contract::Stop;
use crate::io::{self, Io};
use crate::string;
use crate::sys;

/// A word, and a Tiger integer.
#[cfg(target_pointer_width = "64")]
pub type Int = i64;
/// A word, and a Tiger integer.
#[cfg(target_pointer_width = "32")]
pub type Int = i32;

/// The width of integers and pointers.
#[cfg(target_pointer_width = "64")]
const W: Width = Width::W64;
#[cfg(target_pointer_width = "32")]
const W: Width = Width::W32;

/// The bytes of a word.
const WORD: usize = size_of::<Int>();

// ===== messages =============================================================

/// A piece of a message: text, or an integer in decimal.
#[derive(Clone, Copy)]
pub(crate) enum Piece<'a> {
    Text(&'a str),
    Int(i64),
}

/// A line for standard error, cut at its capacity.
struct Line {
    buf: [u8; 192],
    len: usize,
}

impl Line {
    fn new(pieces: &[Piece]) -> Line {
        let mut l = Line {
            buf: [0; 192],
            len: 0,
        };
        for &p in pieces {
            match p {
                Piece::Text(s) => l.push(s.as_bytes()),
                Piece::Int(i) => l.decimal(i),
            }
        }
        l
    }

    fn push(&mut self, bytes: &[u8]) {
        let n = bytes.len().min(self.buf.len() - self.len);
        self.buf[self.len..self.len + n].copy_from_slice(&bytes[..n]);
        self.len += n;
    }

    fn decimal(&mut self, i: i64) {
        let mut digits = [0u8; 20];
        let mut k = digits.len();
        let mut n = i.unsigned_abs();
        loop {
            let (q, r) = div10(n);
            k -= 1;
            digits[k] = b'0' + r;
            n = q;
            if n == 0 {
                break;
            }
        }
        if i < 0 {
            self.push(b"-");
        }
        self.push(&digits[k..]);
    }
}

/// `n / 10` and `n % 10`, by shifts and additions (Hacker's Delight,
/// 10-21): on MIPS32 a 64-bit division is a call to compiler_builtins,
/// which the runtime on SPIM does not have.  The estimate is at most `n /
/// 10`, and the loop corrects it.
fn div10(n: u64) -> (u64, u8) {
    let mut q = (n >> 1) + (n >> 2);
    q += q >> 4;
    q += q >> 8;
    q += q >> 16;
    q += q >> 32;
    q >>= 3;
    let mut r = n - ((q << 3) + (q << 1));
    while r > 9 {
        q += 1;
        r -= 10;
    }
    (q, r as u8)
}

/// Write `<prefix><pieces>` and a newline to standard error, in one write.
fn report(prefix: &str, pieces: &[Piece]) {
    let mut l = Line::new(&[Piece::Text(prefix)]);
    let msg = Line::new(pieces);
    l.push(&msg.buf[..msg.len]);
    l.push(b"\n");
    sys::write_error(&l.buf[..l.len]);
}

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
fn fail(msg: &[Piece]) -> ! {
    report("tiger: ", msg);
    sys::exit(1)
}

/// A bug in the compiler or in this layer: write the message and abort.
pub(crate) fn internal(msg: &[Piece]) -> ! {
    report("tiger: internal error: ", msg);
    sys::abort()
}

fn no_runtime() -> ! {
    internal(&[Piece::Text("no runtime is running on this thread")])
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
    /// Reserve `size` bytes, word-aligned.
    fn reserve(size: usize) -> Option<Arena> {
        let size = size.max(WORD);
        let base = sys::reserve(size, WORD)?;
        Some(Arena {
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
            _ => internal(&[Piece::Text("the arena is full before the room")]),
        }
    }
}

impl Drop for Arena {
    fn drop(&mut self) {
        // SAFETY: `reserve` reserved `base` with this size and alignment.
        unsafe { sys::release(self.base, self.size, WORD) };
    }
}

// ===== the runtime ==========================================================

/// The state of a running program.
pub(crate) struct Runtime {
    io: Io,
    /// The bytes left under the cap.
    room: u64,
    arena: Arena,
}

impl Runtime {
    /// Keep the room left, and place the new string `s`.
    fn string(&mut self, (s, room): (Vec<u8>, u64)) -> *mut u8 {
        self.room = room;
        let p = self.arena.take(WORD + s.len());
        // SAFETY: `p` has room for the length word and the characters.
        unsafe {
            p.cast::<Int>().write(s.len() as Int);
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

/// Run `f` on the running runtime, and end the program if it stops.
fn with_runtime<T>(f: impl FnOnce(&mut Runtime) -> Result<T, Stop>) -> T {
    let r = sys::with_runtime(|rt| match rt {
        Some(rt) => f(rt),
        None => no_runtime(),
    });
    match r {
        Ok(v) => v,
        Err(s) => end(s),
    }
}

/// End the program as `s` says.  The runtime is taken out of its slot
/// first, so that nothing borrows it while the process exits.
fn end(s: Stop) -> ! {
    let Some(mut rt) = sys::with_runtime(Option::take) else {
        no_runtime()
    };
    rt.io.sync();
    match s {
        Stop::Exit(i) => sys::exit(i as i32),
        Stop::Fault(f) => fail(&[Piece::Text(fault_message(f))]),
        Stop::OutOfMemory => fail(&[Piece::Text(OUT_OF_MEMORY)]),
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

impl StartError {
    fn pieces(&self) -> [Piece<'static>; 3] {
        use Piece::*;
        match *self {
            StartError::Cap(c) => {
                [Text("the heap's cap "), Int(c), Text(" is negative")]
            }
            StartError::Reserve(c) => [
                Text("cannot reserve memory for a heap of "),
                Int(c),
                Text(" bytes"),
            ],
            StartError::Running => {
                [Text("a runtime is running already"), Text(""), Text("")]
            }
        }
    }
}

impl fmt::Display for StartError {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        for p in self.pieces() {
            match p {
                Piece::Text(s) => f.write_str(s)?,
                Piece::Int(i) => write!(f, "{i}")?,
            }
        }
        Ok(())
    }
}

impl core::error::Error for StartError {}

/// Start a runtime for a program with a cap of `cap` bytes, which reads
/// and writes through `io`.
pub fn start(cap: i64, io: Io) -> Result<(), StartError> {
    let room = u64::try_from(cap).map_err(|_| StartError::Cap(cap))?;
    // 2 * room < 2^64, since room < 2^63
    let size = usize::try_from(2 * room).map_err(|_| StartError::Reserve(cap));
    sys::with_runtime(|rt| {
        if rt.is_some() {
            return Err(StartError::Running);
        }
        let arena = Arena::reserve(size?).ok_or(StartError::Reserve(cap))?;
        *rt = Some(Runtime { io, room, arena });
        Ok(())
    })
}

/// Stop the runtime after the program's `main` returns: flush standard
/// output and free the arena.  This returns the `Io`, so that a test can
/// read the output kept in memory.
pub fn finish() -> Io {
    let Some(Runtime { mut io, .. }) = sys::with_runtime(Option::take) else {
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
        fail(&e.pieces());
    }
    // SAFETY: the caller's.
    unsafe { main() };
    finish();
    sys::exit(0)
}

// ===== objects ==============================================================

/// The characters of the string at `p`; `nil` is the empty string.
///
/// # Safety
///
/// `p` is null, or it points to a string: its length as an aligned `Int`,
/// then that many bytes, which do not change while the slice lives.
unsafe fn chars<'a>(p: *const u8) -> &'a [u8] {
    if p.is_null() {
        return &[];
    }
    // SAFETY: the caller's.
    let n = unsafe { p.cast::<Int>().read() };
    let Ok(n) = usize::try_from(n) else {
        internal(&[Piece::Text("a string of negative length")])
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
        p.cast::<Int>().write(n as Int);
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
// literal, or a string that the runtime made.  The verified functions take
// and give integers as `i64`; on MIPS32 the values are within `i32`.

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
pub extern "C" fn tiger_lib_exit(i: Int) -> ! {
    end(io::exit(i as i64))
}

/// `ord(s)`.
///
/// # Safety
///
/// `s` is a string (above).
#[unsafe(no_mangle)]
pub unsafe extern "C" fn tiger_lib_ord(s: *const u8) -> Int {
    // SAFETY: the caller's.
    string::ord(unsafe { chars(s) }) as Int
}

/// `chr(i)`.
#[unsafe(no_mangle)]
pub extern "C" fn tiger_lib_chr(i: Int) -> *mut u8 {
    with_runtime(|rt| {
        let r = string::chr(i as i64, rt.room, W)?;
        Ok(rt.string(r))
    })
}

/// `size(s)`.
///
/// # Safety
///
/// `s` is a string (above).
#[unsafe(no_mangle)]
pub unsafe extern "C" fn tiger_lib_size(s: *const u8) -> Int {
    // SAFETY: the caller's.
    string::size(unsafe { chars(s) }, W) as Int
}

/// `substring(s, i, n)`.
///
/// # Safety
///
/// `s` is a string (above).
#[unsafe(no_mangle)]
pub unsafe extern "C" fn tiger_lib_substring(
    s: *const u8,
    i: Int,
    n: Int,
) -> *mut u8 {
    // SAFETY: the caller's.
    let s = unsafe { chars(s) };
    with_runtime(|rt| {
        let r = string::substring(s, i as i64, n as i64, rt.room, W)?;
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
pub extern "C" fn tiger_lib_not(i: Int) -> Int {
    string::not(i as i64) as Int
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
) -> Int {
    // SAFETY: the caller's.
    let (a, b) = unsafe { (chars(a), chars(b)) };
    string::string_eq(a, b) as Int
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
) -> Int {
    // SAFETY: the caller's.
    let (a, b) = unsafe { (chars(a), chars(b)) };
    string::string_cmp(a, b) as Int
}

/// A new record of `n` fields, which the caller then writes.
#[unsafe(no_mangle)]
pub extern "C" fn tiger_lib_alloc_record(n: Int) -> *mut u8 {
    with_runtime(|rt| {
        let room = alloc_record(n as i64, rt.room, W)?;
        // n >= 0 once alloc_record returns
        Ok(rt.block(room, (n as usize).max(1)))
    })
}

/// A new array of `n` copies of the integer `v`.
#[unsafe(no_mangle)]
pub extern "C" fn tiger_lib_init_array(n: Int, v: Int) -> *mut u8 {
    with_runtime(|rt| {
        let room = init_array(n as i64, rt.room, W)?;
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
pub extern "C" fn tiger_lib_init_array_ptr(n: Int, v: *mut u8) -> *mut u8 {
    with_runtime(|rt| {
        let room = init_array_ptr(n as i64, rt.room, W)?;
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
        None => internal(&[
            Piece::Text("unknown fault code "),
            Piece::Int(code as i64),
        ]),
    }
}

// ===== the entry ============================================================

#[cfg(feature = "entry")]
mod entry {
    use super::Int;

    unsafe extern "C" {
        /// The cap of the heap in bytes, from the compiled module.
        safe static tiger_heap_cap: Int;
        /// The compiled main.
        fn tiger_main();
    }

    /// C's `main`: run the compiled program.
    #[cfg(feature = "std")]
    #[unsafe(no_mangle)]
    extern "C" fn main(
        _: core::ffi::c_int,
        _: *const *const core::ffi::c_char,
    ) -> core::ffi::c_int {
        // SAFETY: `tiger_main` is the main of the compiled program.
        unsafe { super::run(tiger_heap_cap as i64, tiger_main) }
    }

    /// The entry on SPIM, which `main` in `spim/sys.s` calls once the
    /// stack is aligned: run the compiled program.
    #[cfg(not(feature = "std"))]
    #[unsafe(no_mangle)]
    extern "C" fn tiger_lib_start() -> ! {
        // SAFETY: `tiger_main` is the main of the compiled program.
        unsafe { super::run(tiger_heap_cap as i64, tiger_main) }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn div10_divides_by_ten() {
        let mut cases: Vec<u64> = (0..100_000).collect();
        let mut x: u64 = 0x9e37_79b9_7f4a_7c15;
        for _ in 0..100_000 {
            x ^= x << 13;
            x ^= x >> 7;
            x ^= x << 17;
            cases.push(x);
            cases.push(x >> (x % 64));
        }
        cases.extend([u64::MAX, u64::MAX - 1, 1 << 63, (1 << 63) - 1]);
        for n in cases {
            assert_eq!(div10(n), (n / 10, (n % 10) as u8), "{n}");
        }
    }

    #[test]
    fn a_line_has_the_pieces() {
        use Piece::*;
        let l = Line::new(&[Text("a "), Int(-42), Text(" "), Int(i64::MIN)]);
        assert_eq!(&l.buf[..l.len], b"a -42 -9223372036854775808");
    }
}
