//! The functions on strings and integers: `ord`, `chr`, `size`,
//! `substring`, `concat`, `not`, and the comparisons `string_eq` and
//! `string_cmp` that compiled code calls for `=`, `<>`, `<`, `<=`, `>`
//! and `>=` on strings.
//!
//! A string argument is a slice of its characters.  A function that makes
//! a string checks its arguments first, as the contract does, then the
//! room: it computes the bytes the string takes (`string_bytes`) where they
//! cannot overflow, before it makes the string.  Indices are compared in
//! wider integers, so `substring(s, i, n)` with `i + n` beyond `i64` is a
//! fault, not an overflow.
use crate::contract::*;
use rust_alloc::vec;
use rust_alloc::vec::Vec;
#[allow(unused_imports)] // used only in specifications and proofs
use tiger_opt::ir::*;
#[allow(unused_imports)] // used only in specifications and proofs
use tiger_opt::lir::*;
use tiger_opt::sem::*;
use vstd::prelude::*;
use vstd::slice::*;

verus! {

/// The integer `n`, wrapped to `W` bits, as `size` returns a length.
fn wrap_len(n: usize, w: Width) -> (r: i64)
    ensures
        r as int == wrap(n as int, w),
{
    let (half, m): (u128, u128) = match w {
        Width::W32 => (0x8000_0000, 0x1_0000_0000),
        Width::W64 => (0x8000_0000_0000_0000, 0x1_0000_0000_0000_0000),
    };
    // wrap(n) = (n - MIN) mod 2^W + MIN, with MIN = -half, on naturals
    let t = (n as u128 + half) % m;
    ((t as i128) - (half as i128)) as i64
}

/// `ord(s)`: the first character of `s`, or `-1` if `s` is empty.
pub fn ord(s: &[u8]) -> (r: i64)
    ensures
        forall|vs: Seq<Val>, h: Heap, wd: World, room: nat, w: Width|
            str_of(h, ptr_arg(vs, 0)) == s@ ==> returns_int(
                #[trigger] rt_contract(LRt::Lib(Lib::Ord), vs, h, wd, room, w),
                r as int,
                h,
                wd,
                room,
            ),
{
    let r = if s.is_empty() {
        -1
    } else {
        s[0] as i64
    };
    proof {
        reveal(rt_call);
    }
    r
}

/// `chr(i)`: the string of the one character `i`; a fault `ChrRange` if
/// `i` is not a byte.
pub fn chr(i: i64, room: u64, w: Width) -> (r: Result<(Vec<u8>, u64), Stop>)
    ensures
        forall|vs: Seq<Val>, h: Heap, wd: World|
            int_arg(vs, 0) == i as int ==> str_ends(
                r,
                #[trigger] rt_contract(
                    LRt::Lib(Lib::Chr),
                    vs,
                    h,
                    wd,
                    room as nat,
                    w,
                ),
                h,
                wd,
            ),
{
    proof {
        reveal(rt_call);
    }
    if !(0..=255).contains(&i) {
        return Err(Stop::Fault(Fault::ChrRange));
    }
    let need = string_bytes(1, w);
    if need > room as u128 {
        return Err(Stop::OutOfMemory);
    }
    let s = vec![i as u8];
    proof {
        assert(s@ =~= seq![i as u8]);
    }
    Ok((s, room - need as u64))
}

/// `size(s)`: the number of characters of `s`, wrapped to `W` bits (which
/// only a string longer than any cap allows would need).
pub fn size(s: &[u8], w: Width) -> (r: i64)
    ensures
        forall|vs: Seq<Val>, h: Heap, wd: World, room: nat|
            str_of(h, ptr_arg(vs, 0)) == s@ ==> returns_int(
                #[trigger] rt_contract(LRt::Lib(Lib::Size), vs, h, wd, room, w),
                r as int,
                h,
                wd,
                room,
            ),
{
    let r = wrap_len(s.len(), w);
    proof {
        reveal(rt_call);
    }
    r
}

/// `substring(s, i, n)`: the `n` characters of `s` from position `i`; a
/// fault `SubstringRange` unless they are all in `s`.
pub fn substring(s: &[u8], i: i64, n: i64, room: u64, w: Width) -> (r: Result<
    (Vec<u8>, u64),
    Stop,
>)
    ensures
        forall|vs: Seq<Val>, h: Heap, wd: World|
            str_of(h, ptr_arg(vs, 0)) == s@ && int_arg(vs, 1) == i as int
                && int_arg(vs, 2) == n as int ==> str_ends(
                r,
                #[trigger] rt_contract(
                    LRt::Lib(Lib::Substring),
                    vs,
                    h,
                    wd,
                    room as nat,
                    w,
                ),
                h,
                wd,
            ),
{
    proof {
        reveal(rt_call);
    }
    // i + n in a wider integer: it may not fit in i64
    if i < 0 || n < 0 || (i as i128) + (n as i128) > s.len() as i128 {
        return Err(Stop::Fault(Fault::SubstringRange));
    }
    // { 0 <= i, 0 <= n, i + n <= len(s) }
    let (start, end) = (i as usize, i as usize + n as usize);
    let need = string_bytes(n as usize, w);
    if need > room as u128 {
        return Err(Stop::OutOfMemory);
    }
    let part = slice_to_vec(slice_subrange(s, start, end));
    Ok((part, room - need as u64))
}

/// `concat(a, b)`: the characters of `a`, then those of `b`.
pub fn concat(a: &[u8], b: &[u8], room: u64, w: Width) -> (r: Result<
    (Vec<u8>, u64),
    Stop,
>)
    ensures
        forall|vs: Seq<Val>, h: Heap, wd: World|
            str_of(h, ptr_arg(vs, 0)) == a@ && str_of(h, ptr_arg(vs, 1)) == b@
                ==> str_ends(
                r,
                #[trigger] rt_contract(
                    LRt::Lib(Lib::Concat),
                    vs,
                    h,
                    wd,
                    room as nat,
                    w,
                ),
                h,
                wd,
            ),
{
    proof {
        reveal(rt_call);
    }
    // the bytes first, in a wider integer; then the string
    let need = string_bytes(a.len(), w) + b.len() as u128;
    if need > room as u128 {
        return Err(Stop::OutOfMemory);
    }
    let mut s = slice_to_vec(a);
    let mut rest = slice_to_vec(b);
    s.append(&mut rest);
    Ok((s, room - need as u64))
}

/// `not(i)`: `1` if `i` is `0`, `0` otherwise.
pub fn not(i: i64) -> (r: i64)
    ensures
        forall|vs: Seq<Val>, h: Heap, wd: World, room: nat, w: Width|
            int_arg(vs, 0) == i as int ==> returns_int(
                #[trigger] rt_contract(LRt::Lib(Lib::Not), vs, h, wd, room, w),
                r as int,
                h,
                wd,
                room,
            ),
{
    proof {
        reveal(rt_call);
    }
    if i == 0 {
        1
    } else {
        0
    }
}

/// `a` and `b` have the same characters.
fn bytes_eq(a: &[u8], b: &[u8]) -> (r: bool)
    ensures
        r == (a@ == b@),
{
    if a.len() != b.len() {
        return false;
    }
    let mut k: usize = 0;
    while k < a.len()
        invariant
            k <= a@.len(),
            a@.len() == b@.len(),
            forall|j: int| 0 <= j < k ==> a@[j] == b@[j],
        decreases a@.len() - k,
    {
        if a[k] != b[k] {
            return false;
        }
        k += 1;
    }
    proof {
        assert(a@ =~= b@);
    }
    true
}

/// `string_eq(a, b)`: `1` if `a` and `b` have the same characters, `0`
/// otherwise.
pub fn string_eq(a: &[u8], b: &[u8]) -> (r: i64)
    ensures
        forall|vs: Seq<Val>, h: Heap, wd: World, room: nat, w: Width|
            str_of(h, ptr_arg(vs, 0)) == a@ && str_of(h, ptr_arg(vs, 1)) == b@
                ==> returns_int(
                #[trigger] rt_contract(
                    LRt::Lib(Lib::StringEq),
                    vs,
                    h,
                    wd,
                    room,
                    w,
                ),
                r as int,
                h,
                wd,
                room,
            ),
{
    let r = if bytes_eq(a, b) {
        1
    } else {
        0
    };
    proof {
        reveal(rt_call);
    }
    r
}

/// The characters of `s` from position `k` on.
spec fn from_k(s: Seq<u8>, k: int) -> Seq<u8> {
    s.subrange(k, s.len() as int)
}

/// The order of `a` and `b`: `-1`, `0` or `1`, comparing them character
/// by character as unsigned bytes, a proper prefix first.
fn bytes_cmp(a: &[u8], b: &[u8]) -> (r: i64)
    ensures
        r as int == compare(a@, b@),
{
    let mut k: usize = 0;
    proof {
        assert(from_k(a@, 0) =~= a@);
        assert(from_k(b@, 0) =~= b@);
    }
    while k < a.len() && k < b.len()
        invariant
            k <= a@.len(),
            k <= b@.len(),
            compare(a@, b@) == compare(
                from_k(a@, k as int),
                from_k(b@, k as int),
            ),
        decreases a@.len() - k,
    {
        let (x, y) = (a[k], b[k]);
        proof {
            // { the rest of each string starts with x and y }
            assert(from_k(a@, k as int)[0] == x);
            assert(from_k(b@, k as int)[0] == y);
        }
        if x < y {
            return -1;
        }
        if x > y {
            return 1;
        }
        proof {
            // { x = y: the order is that of what follows }
            let (ra, rb) = (from_k(a@, k as int), from_k(b@, k as int));
            assert(ra.drop_first() =~= from_k(a@, k + 1));
            assert(rb.drop_first() =~= from_k(b@, k + 1));
        }
        k += 1;
    }
    // { one of them has no characters left }
    if k == a.len() {
        if k == b.len() {
            0
        } else {
            -1
        }
    } else {
        1
    }
}

/// `string_cmp(a, b)`: `-1`, `0` or `1` as `a` comes before, equals or
/// comes after `b` in lexicographic order of unsigned bytes, a proper
/// prefix first.
pub fn string_cmp(a: &[u8], b: &[u8]) -> (r: i64)
    ensures
        forall|vs: Seq<Val>, h: Heap, wd: World, room: nat, w: Width|
            str_of(h, ptr_arg(vs, 0)) == a@ && str_of(h, ptr_arg(vs, 1)) == b@
                ==> returns_int(
                #[trigger] rt_contract(
                    LRt::Lib(Lib::StringCmp),
                    vs,
                    h,
                    wd,
                    room,
                    w,
                ),
                r as int,
                h,
                wd,
                room,
            ),
{
    let r = bytes_cmp(a, b);
    proof {
        reveal(rt_call);
    }
    r
}

} // verus!
