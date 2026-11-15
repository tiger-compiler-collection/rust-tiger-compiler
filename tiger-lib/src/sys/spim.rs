//! MIPS32 on SPIM, through SPIM's system calls. The calls themselves are in
//! `spim/sys.s`, which goes with the compiled program and this runtime into
//! the one file that SPIM loads.
//!
//! A program on SPIM has one thread, so the runtime's slot is a global.
//! Memory comes from `sbrk`: the arena once, at the start, and the
//! runtime's own temporary vectors from a heap that grows by chunks.

use core::alloc::{GlobalAlloc, Layout};
use core::cell::{Cell, RefCell};
use core::panic::PanicInfo;

use crate::abi::Runtime;

unsafe extern "C" {
    /// `write(fd, buf, n)` (syscall 15): the bytes written.
    fn spim_write(fd: u32, buf: *const u8, n: u32) -> i32;
    /// `read(fd, buf, n)` (syscall 14): the bytes read, 0 at the end.
    fn spim_read(fd: u32, buf: *mut u8, n: u32) -> i32;
    /// `sbrk(n)` (syscall 9): `n` more bytes of memory.
    fn spim_sbrk(n: u32) -> *mut u8;
    /// `exit2(code)` (syscall 17).
    fn spim_exit2(code: i32) -> !;
}

/// Write all of `bytes` to the file `fd`.
fn write_all(fd: u32, mut bytes: &[u8]) {
    while !bytes.is_empty() {
        // SAFETY: the bytes are valid for their length.
        let n = unsafe { spim_write(fd, bytes.as_ptr(), bytes.len() as u32) };
        if n <= 0 {
            return;
        }
        bytes = &bytes[n as usize..];
    }
}

/// The size of the buffer of standard output.
const BUFFER: usize = 512;

/// Standard output, buffered, and standard input.
pub struct Console {
    buf: [u8; BUFFER],
    len: usize,
}

impl Console {
    pub fn new() -> Console {
        Console {
            buf: [0; BUFFER],
            len: 0,
        }
    }

    pub fn write(&mut self, bytes: &[u8]) {
        if self.len + bytes.len() > BUFFER {
            self.flush();
        }
        if bytes.len() >= BUFFER {
            write_all(1, bytes);
        } else {
            self.buf[self.len..self.len + bytes.len()].copy_from_slice(bytes);
            self.len += bytes.len();
        }
    }

    pub fn flush(&mut self) {
        write_all(1, &self.buf[..self.len]);
        self.len = 0;
    }

    /// The next byte of standard input, after standard output is flushed;
    /// `None` at the end. SPIM's `read_char` gives `\n` at the end, so
    /// this reads with `read`.
    pub fn read(&mut self) -> Option<u8> {
        self.flush();
        let mut c = 0u8;
        // SAFETY: one byte at `c`.
        (unsafe { spim_read(0, &mut c, 1) } == 1).then_some(c)
    }
}

/// Write `bytes` to standard error, which is not buffered.
pub fn write_error(bytes: &[u8]) {
    write_all(2, bytes);
}

/// End the program with code `code`.
pub fn exit(code: i32) -> ! {
    // SAFETY: a system call.
    unsafe { spim_exit2(code) }
}

/// End the program at once, for a bug in the runtime or the compiler: the
/// code a shell gives a process that `SIGABRT` kills.
pub fn abort() -> ! {
    exit(134)
}

/// `size` more bytes from `sbrk`, aligned to `align`, or `None` if SPIM
/// gives none.
fn sbrk(size: usize, align: usize) -> Option<*mut u8> {
    let n = size.checked_add(align)?;
    let n = u32::try_from(n).ok()?;
    // SAFETY: a system call.
    let p = unsafe { spim_sbrk(n) } as usize;
    (p != 0 && p != usize::MAX).then(|| p.next_multiple_of(align) as *mut u8)
}

/// Reserve `size` bytes aligned to `align`.
pub fn reserve(size: usize, align: usize) -> Option<*mut u8> {
    sbrk(size, align)
}

/// Give back what `reserve` gave: SPIM's memory only grows, so nothing.
///
/// # Safety
///
/// None needed; the signature is the host's.
pub unsafe fn release(_: *mut u8, _: usize, _: usize) {}

/// A cell for a program with one thread.
struct Single<T>(T);

// SAFETY: a program on SPIM has one thread.
unsafe impl<T> Sync for Single<T> {}

static RUNTIME: Single<RefCell<Option<Runtime>>> = Single(RefCell::new(None));

/// Run `f` on the slot of the runtime.
pub fn with_runtime<R>(f: impl FnOnce(&mut Option<Runtime>) -> R) -> R {
    f(&mut RUNTIME.0.borrow_mut())
}

// ----- the heap of the runtime's temporary vectors -------------------------

/// The bytes that the heap takes from `sbrk` at a time, at least.
const CHUNK: usize = 16 << 10;

/// A bump allocator: the vectors that the verified functions build are
/// temporaries, which the ABI layer copies into the arena and drops, so
/// freeing the last block and growing it in place keep the heap small.
struct Heap {
    /// The free bytes are `top..end`.
    top: Cell<usize>,
    end: Cell<usize>,
    /// The start of the last block.
    last: Cell<usize>,
}

impl Heap {
    /// A block for `l` from `top..end`, or `None` if it does not fit.
    fn take(&self, l: Layout) -> Option<usize> {
        let start = self.top.get().checked_next_multiple_of(l.align())?;
        let stop = start.checked_add(l.size())?;
        (stop <= self.end.get()).then(|| {
            self.last.set(start);
            self.top.set(stop);
            start
        })
    }
}

unsafe impl GlobalAlloc for Heap {
    unsafe fn alloc(&self, l: Layout) -> *mut u8 {
        if let Some(p) = self.take(l) {
            return p as *mut u8;
        }
        let Some(p) = sbrk(l.size().max(CHUNK), l.align()) else {
            return core::ptr::null_mut();
        };
        self.top.set(p as usize);
        self.end.set(p as usize + l.size().max(CHUNK));
        self.take(l).map_or(core::ptr::null_mut(), |p| p as *mut u8)
    }

    unsafe fn dealloc(&self, p: *mut u8, l: Layout) {
        if p as usize == self.last.get()
            && p as usize + l.size() == self.top.get()
        {
            self.top.set(p as usize);
        }
    }

    unsafe fn realloc(&self, p: *mut u8, l: Layout, new: usize) -> *mut u8 {
        let at = p as usize;
        if at == self.last.get()
            && at + l.size() == self.top.get()
            && at + new <= self.end.get()
        {
            self.top.set(at + new);
            return p;
        }
        // SAFETY: `l` with the new size is a layout, as `realloc` requires.
        let new_l =
            unsafe { Layout::from_size_align_unchecked(new, l.align()) };
        // SAFETY: the allocator's own functions, on the caller's block.
        unsafe {
            let q = self.alloc(new_l);
            if !q.is_null() {
                core::ptr::copy_nonoverlapping(p, q, l.size().min(new));
                self.dealloc(p, l);
            }
            q
        }
    }
}

// SAFETY: a program on SPIM has one thread.
unsafe impl Sync for Heap {}

#[global_allocator]
static HEAP: Heap = Heap {
    top: Cell::new(0),
    end: Cell::new(0),
    last: Cell::new(usize::MAX),
};

/// A panic is a bug in the runtime (the verified functions do not panic):
/// an internal error.
#[panic_handler]
fn panic(_: &PanicInfo) -> ! {
    crate::abi::internal(&[crate::abi::Piece::Text("a panic")])
}
