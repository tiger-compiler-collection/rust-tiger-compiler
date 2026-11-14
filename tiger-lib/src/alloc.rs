//! The functions that make records and arrays: `alloc_record`,
//! `init_array` and `init_array_ptr`.
//!
//! What is verified here is what they decide: a fault `NegativeSize` for
//! an array of negative length, the bytes the new block takes (a word per
//! value and at least one for a record, the length word and a word per
//! element for an array), computed where they cannot overflow before they
//! are compared with the room, and the room left.  Each function returns
//! the room left; the block itself is what the contract says
//! (`lir::fresh_words`, `lir::array_words`), which the layer below places
//! at the next block: `n` words that the caller then writes for a record,
//! the length and then `n` copies of the value for an array.
use crate::contract::*;
#[allow(unused_imports)] // used only in specifications and proofs
use tiger_opt::ir::*;
use tiger_opt::lir::*;
use tiger_opt::sem::*;
use vstd::prelude::*;

verus! {

/// The contract's outcome `out` makes the block `o` at the heap's next
/// block, in the world `wd`, and leaves the room `r` says; or it stops as
/// `r` says.
pub open spec fn makes(
    r: Result<u64, Stop>,
    out: RtOut,
    o: Obj,
    h: Heap,
    wd: World,
) -> bool {
    match r {
        Ok(room2) => out == RtOut::Ret(
            Some(Val::Ptr(Ptr::Ref(h.next))),
            alloc(h, o),
            wd,
            room2 as nat,
        ),
        Err(stop) => stops(out, stop, wd),
    }
}

/// Take `words` words from the room: what is left, or `OutOfMemory`.
fn take_words(words: u128, room: u64, w: Width) -> (r: Result<u64, Stop>)
    requires
        words <= 0x1_0000_0000_0000_0000,
    ensures
        ({
            let need = words * word_bytes(w);
            &&& need > room ==> r == Err::<u64, Stop>(Stop::OutOfMemory)
            &&& need <= room ==> r == Ok::<u64, Stop>((room - need) as u64)
        }),
{
    let need = words * word_size(w) as u128;
    if need > room as u128 {
        Err(Stop::OutOfMemory)
    } else {
        Ok(room - need as u64)
    }
}

/// `alloc_record(n)`: a new block of `n` words for a record, which the
/// caller then writes; it takes a word even when `n` is `0`, so that every
/// empty record has an address of its own.
pub fn alloc_record(n: i64, room: u64, w: Width) -> (r: Result<u64, Stop>)
    ensures
        forall|vs: Seq<Val>, h: Heap, wd: World|
            int_arg(vs, 0) == n as int ==> makes(
                r,
                #[trigger] rt_contract(
                    LRt::AllocRecord,
                    vs,
                    h,
                    wd,
                    room as nat,
                    w,
                ),
                fresh_words(h.next, n as nat),
                h,
                wd,
            ),
{
    if n < 0 {
        return Err(Stop::Fault(Fault::NegativeSize));
    }
    let words: u128 = if n == 0 {
        1
    } else {
        n as u128
    };
    take_words(words, room, w)
}

/// The words of an array of `n` elements: its length, then the elements.
fn array_take(n: i64, room: u64, w: Width) -> (r: Result<u64, Stop>)
    ensures
        n < 0 ==> r == Err::<u64, Stop>(Stop::Fault(Fault::NegativeSize)),
        n >= 0 ==> ({
            let need = (n + 1) * word_bytes(w);
            &&& need > room ==> r == Err::<u64, Stop>(Stop::OutOfMemory)
            &&& need <= room ==> r == Ok::<u64, Stop>((room - need) as u64)
        }),
{
    if n < 0 {
        return Err(Stop::Fault(Fault::NegativeSize));
    }
    // n + 1 in a wider integer: n may be i64::MAX
    take_words(n as u128 + 1, room, w)
}

/// `init_array(n, v)`: a new array of `n` copies of the integer `v`, its
/// length first; a fault `NegativeSize` if `n < 0`.
pub fn init_array(n: i64, room: u64, w: Width) -> (r: Result<u64, Stop>)
    ensures
        forall|vs: Seq<Val>, h: Heap, wd: World|
            int_arg(vs, 0) == n as int ==> makes(
                r,
                #[trigger] rt_contract(
                    LRt::InitArray,
                    vs,
                    h,
                    wd,
                    room as nat,
                    w,
                ),
                array_words(n as int, Val::Int(int_arg(vs, 1))),
                h,
                wd,
            ),
{
    array_take(n, room, w)
}

/// `init_array_ptr(n, p)`: a new array of `n` copies of the pointer `p`,
/// its length first; a fault `NegativeSize` if `n < 0`.
pub fn init_array_ptr(n: i64, room: u64, w: Width) -> (r: Result<u64, Stop>)
    ensures
        forall|vs: Seq<Val>, h: Heap, wd: World|
            int_arg(vs, 0) == n as int ==> makes(
                r,
                #[trigger] rt_contract(
                    LRt::InitArrayPtr,
                    vs,
                    h,
                    wd,
                    room as nat,
                    w,
                ),
                array_words(n as int, Val::Ptr(ptr_arg(vs, 1))),
                h,
                wd,
            ),
{
    array_take(n, room, w)
}

} // verus!
