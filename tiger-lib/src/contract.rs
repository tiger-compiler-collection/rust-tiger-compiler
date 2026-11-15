//! How the result of a runtime function is stated against the runtime's
//! contract (`tiger_opt::lir::rt_contract`): it returns an integer or a new
//! string, makes a block, or stops the program (`Stop`).
#[allow(unused_imports)] // used only in specifications and proofs
use rust_alloc::vec::Vec;
use tiger_opt::lir::*;
use tiger_opt::sem::*;
use vstd::prelude::*;

verus! {

/// How a runtime function ends the program instead of returning.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Stop {
    /// A fault of the runtime's own: `chr`, `substring`, or an array of
    /// negative length.
    Fault(Fault),
    /// `exit(code)`.
    Exit(i64),
    /// No room for the object the function makes.
    OutOfMemory,
}

/// The contract's outcome `out` is the stop `s`, in the world `wd`.
pub open spec fn stops(out: RtOut, s: Stop, wd: World) -> bool {
    match s {
        Stop::Fault(f) => out == RtOut::Fault(f, wd),
        Stop::Exit(c) => out == RtOut::Exit(c as int, wd),
        Stop::OutOfMemory => out == RtOut::OutOfMemory(wd),
    }
}

/// The contract's outcome `out` returns the integer `v`, and leaves the
/// heap, the world and the room as they were.
pub open spec fn returns_int(
    out: RtOut,
    v: int,
    h: Heap,
    wd: World,
    room: nat,
) -> bool {
    out == RtOut::Ret(Some(Val::Int(v)), h, wd, room)
}

/// The contract's outcome `out` returns a new string `s`, at the heap's
/// next block, in the world `wd`, with `room2` bytes left.
pub open spec fn returns_str(
    out: RtOut,
    s: Seq<u8>,
    h: Heap,
    wd: World,
    room2: nat,
) -> bool {
    out == RtOut::Ret(
        Some(Val::Ptr(Ptr::Ref(h.next))),
        alloc(h, Obj::Bytes(s)),
        wd,
        room2,
    )
}

/// A function that makes a string ended as `r` says: with the new string
/// and the room left, or stopped.
pub open spec fn str_ends(
    r: Result<(Vec<u8>, u64), Stop>,
    out: RtOut,
    h: Heap,
    wd: World,
) -> bool {
    match r {
        Ok((s, room2)) => returns_str(out, s@, h, wd, room2 as nat),
        Err(stop) => stops(out, stop, wd),
    }
}

/// The bytes a new string of `n` characters takes from the room: its
/// length word and its characters, as `lir::obj_bytes` counts them.
pub fn string_bytes(n: usize, w: Width) -> (r: u128)
    ensures
        r as int == word_bytes(w) + n,
{
    word_size(w) as u128 + n as u128
}

} // verus!
