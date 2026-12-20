// SPDX-License-Identifier: LicenseRef-MITNC-1.0

//! The 64-bit hosts, through Rust's standard library.

use std::alloc::{Layout, alloc_zeroed, dealloc};
use std::cell::RefCell;
use std::io::{BufWriter, Read, Stdin, Stdout, Write};
use std::process;

use crate::abi::Runtime;

/// Standard output, buffered, and standard input.
pub struct Console {
    out: BufWriter<Stdout>,
    input: Stdin,
}

impl Console {
    pub fn new() -> Console {
        Console {
            out: BufWriter::new(std::io::stdout()),
            input: std::io::stdin(),
        }
    }

    pub fn write(&mut self, bytes: &[u8]) {
        let _ = self.out.write_all(bytes);
    }

    pub fn flush(&mut self) {
        let _ = self.out.flush();
    }

    /// The next byte of standard input, after standard output is flushed;
    /// `None` at the end.
    pub fn read(&mut self) -> Option<u8> {
        self.flush();
        let mut c = [0u8];
        match self.input.read(&mut c) {
            Ok(1) => Some(c[0]),
            _ => None,
        }
    }
}

/// Write `bytes` to standard error, which is not buffered.
pub fn write_error(bytes: &[u8]) {
    let _ = std::io::stderr().write_all(bytes);
}

pub fn exit(code: i32) -> ! {
    process::exit(code)
}

/// End the process at once, for a bug in the runtime or the compiler.
pub fn abort() -> ! {
    process::abort()
}

/// Reserve `size` bytes aligned to `align`, zeroed. The OS provides the
/// pages when they are first touched.
pub fn reserve(size: usize, align: usize) -> Option<*mut u8> {
    let layout = Layout::from_size_align(size, align).ok()?;
    // SAFETY: the caller asks for at least one byte.
    let base = unsafe { alloc_zeroed(layout) };
    (!base.is_null()).then_some(base)
}

/// Give back what `reserve(size, align)` gave.
///
/// # Safety
///
/// `base` is what `reserve(size, align)` returned, given back once.
pub unsafe fn release(base: *mut u8, size: usize, align: usize) {
    let layout = Layout::from_size_align(size, align).unwrap();
    // SAFETY: the caller's.
    unsafe { dealloc(base, layout) }
}

std::thread_local! {
    static RUNTIME: RefCell<Option<Runtime>> = const { RefCell::new(None) };
}

/// Run `f` on the slot of this thread's runtime. Each thread has one, so
/// that tests run programs on several threads at once.
pub fn with_runtime<R>(f: impl FnOnce(&mut Option<Runtime>) -> R) -> R {
    RUNTIME.with_borrow_mut(f)
}
