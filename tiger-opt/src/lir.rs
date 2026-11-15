//! A model of the subset of LLVM IR that code generation emits
//! (specification and data types).
//!
//! The machine state (`LState`) has slots, a heap, the outside world, and the
//! room left for the allocator.  A function (`LFun`) is a control-flow graph
//! of basic blocks, and `run_cfg` runs it.  The section "Code generation" of
//! `README.md` explains the model.

use crate::ir::*;
#[allow(unused_imports)] // used only in specifications and proofs
use crate::prog::*;
use crate::sem::*;
use alloc::vec::Vec;
use vstd::prelude::*;

verus! {

// ===== the machine state ================================================

/// A slot (`alloca`): of type `iW` among the integer registers, `ptr`
/// among the pointer registers.  The IR's temporaries are the registers
/// below the program's scratch base; code generation allocates scratch
/// registers above it.  The address of a slot never escapes, so the slots
/// are not part of the heap, as CompCert treats local variables whose
/// address is not taken.
pub type Reg = u32;

/// The heap: the IR's memory type, but each block laid out for the target
/// (`layout.rs`), an array with its length first.  Each value takes one
/// word of `W` bits, because pointers have `W` bits on each planned target.
/// A target with narrower pointers, such as wasm32, needs another model.
pub type Heap = Mem;

/// Machine state: integer and pointer slots, the heap, the outside world,
/// and the room left for the runtime to allocate.  A slot that was never
/// set reads as `0` or `null` (code generation clears every slot on
/// entry).  Integers in slots are stored as `i64`, and truncated to the
/// target width when read.
pub struct LState {
    pub ints: Map<Reg, i64>,
    pub ptrs: Map<Reg, Ptr>,
    pub heap: Heap,
    pub world: World,
    /// How many more bytes the runtime can allocate: its cap less what it
    /// has allocated (`RUNTIME_SPEC.md` §6).
    pub room: nat,
}

pub open spec fn read_reg(st: LState, r: Reg, w: Width) -> int {
    if st.ints.dom().contains(r) {
        wrap(st.ints[r] as int, w)
    } else {
        0
    }
}

pub open spec fn read_preg(st: LState, r: Reg) -> Ptr {
    if st.ptrs.dom().contains(r) {
        st.ptrs[r]
    } else {
        Ptr::Null
    }
}

/// Opaque, so that proofs about long instruction sequences do not reason
/// about nested map updates; `lemma_set_reg` gives its meaning.
#[verifier::opaque]
pub open spec fn set_reg(st: LState, r: Reg, v: int) -> LState {
    LState {
        ints: st.ints.insert(r, v as i64),
        ptrs: st.ptrs,
        heap: st.heap,
        world: st.world,
        room: st.room,
    }
}

/// Opaque, as `set_reg` is; `lemma_set_preg` gives its meaning.
#[verifier::opaque]
pub open spec fn set_preg(st: LState, r: Reg, p: Ptr) -> LState {
    LState {
        ints: st.ints,
        ptrs: st.ptrs.insert(r, p),
        heap: st.heap,
        world: st.world,
        room: st.room,
    }
}

pub open spec fn with_heap(st: LState, h: Heap) -> LState {
    LState {
        ints: st.ints,
        ptrs: st.ptrs,
        heap: h,
        world: st.world,
        room: st.room,
    }
}

/// Reading after a write: the written register reads `v` truncated to `W`
/// bits, and nothing else changes.
pub proof fn lemma_set_reg(st: LState, r: Reg, v: int, w: Width)
    requires
        i64::MIN <= v <= i64::MAX,
    ensures
        read_reg(set_reg(st, r, v), r, w) == wrap(v, w),
        forall|q: Reg|
            q != r ==> #[trigger] read_reg(set_reg(st, r, v), q, w)
                == read_reg(st, q, w),
        set_reg(st, r, v).ptrs == st.ptrs,
        set_reg(st, r, v).heap == st.heap,
        set_reg(st, r, v).world == st.world,
        set_reg(st, r, v).room == st.room,
{
    reveal(set_reg);
}

/// Reading after a write of a pointer register: it reads `p`, and nothing
/// else changes.
pub proof fn lemma_set_preg(st: LState, r: Reg, p: Ptr)
    ensures
        read_preg(set_preg(st, r, p), r) == p,
        forall|q: Reg|
            q != r ==> #[trigger] read_preg(set_preg(st, r, p), q)
                == read_preg(st, q),
        set_preg(st, r, p).ints == st.ints,
        set_preg(st, r, p).heap == st.heap,
        set_preg(st, r, p).world == st.world,
        set_preg(st, r, p).room == st.room,
{
    reveal(set_preg);
}

/// The state a compiled program starts in, reading `input`, with a cap of
/// `cap` bytes for the runtime to allocate: string literal `k` is block
/// `k` (a global constant), and no slot is set.
pub open spec fn init_state(
    strs: Seq<Vec<u8>>,
    input: Seq<u8>,
    cap: nat,
) -> LState {
    LState {
        ints: Map::empty(),
        ptrs: Map::empty(),
        heap: init_mem(strs),
        world: World { events: Seq::empty(), input },
        room: cap,
    }
}

// ===== the heap =========================================================

/// Bytes per word: `W / 8`.
pub open spec fn word_bytes(w: Width) -> int {
    match w {
        Width::W32 => 4,
        Width::W64 => 8,
    }
}

/// The word size, for code generation.
pub fn word_size(w: Width) -> (s: i64)
    ensures
        s as int == word_bytes(w),
{
    match w {
        Width::W32 => 4,
        Width::W64 => 8,
    }
}

/// The word at byte offset `off` of the object `p` points to: there is one
/// if `p` points to an object of words and `off` is a multiple of the word
/// size inside it.
///
/// Opaque, so that proofs about other instructions do not reason about its
/// division and remainder: `step` mentions it in every case of its match.
#[verifier::opaque]
pub open spec fn word_at(h: Heap, p: Ptr, off: int, w: Width) -> Option<Loc> {
    let s = word_bytes(w);
    match p {
        Ptr::Ref(b) => if 0 <= off && off % s == 0 && off / s < words_len(
            h,
            b,
        ) {
            Some(Loc { block: b, index: (off / s) as nat })
        } else {
            None
        },
        Ptr::Null => None,
    }
}

/// Word `k` of an object of words is at byte offset `k * W/8`.
pub proof fn lemma_word_at(h: Heap, b: Block, k: int, w: Width)
    requires
        0 <= k < words_len(h, b),
    ensures
        word_at(h, Ptr::Ref(b), k * word_bytes(w), w) == Some(
            Loc { block: b, index: k as nat },
        ),
{
    reveal(word_at);
    let s = word_bytes(w);
    vstd::arithmetic::div_mod::lemma_mod_multiples_basic(k, s);
    vstd::arithmetic::div_mod::lemma_div_multiples_vanish(k, s);
    assert(k * s == s * k) by (nonlinear_arith);
    assert(0 <= k * s) by (nonlinear_arith)
        requires
            0 <= k,
            0 < s,
    ;
}

// ===== instructions =====================================================

#[derive(Clone, Copy, Debug)]
pub enum Opd {
    Reg(Reg),
    /// An `iW` constant: truncated to `W` bits.
    Imm(i64),
}

/// A pointer operand.
#[derive(Clone, Copy, Debug)]
pub enum POpd {
    Reg(Reg),
    /// `null`.
    Null,
    /// String literal `k`: a global constant, block `k` of the heap.
    Str(u32),
}

#[derive(Clone, Copy, Debug)]
pub enum Arith {
    Add,
    Sub,
    Mul,
}

#[derive(Clone, Copy, Debug)]
pub enum Pred {
    Slt,
    Sle,
    Eq,
    Ne,
}

/// An operand of a call: an integer or a pointer.
#[derive(Clone, Copy, Debug)]
pub enum LArg {
    Int(Opd),
    Ptr(POpd),
}

/// The register a call's result goes to: an integer or a pointer one.
#[derive(Clone, Copy, Debug)]
pub enum LDst {
    Int(Reg),
    Ptr(Reg),
}

/// A function of the runtime library that compiled code calls: the IR's
/// `Sys` and `Lib` functions, and the allocation functions that code
/// generation expands the IR's `Alloc` functions into.
#[derive(Clone, Copy, Debug)]
pub enum LRt {
    Sys(Sys),
    Lib(Lib),
    /// `alloc_record(n)`: a new block of `n` words, which the caller then
    /// writes.  Their contents are unspecified (`junk`).
    AllocRecord,
    /// `init_array(n, v)`: a new array of `n` copies of the integer `v`,
    /// its length first.
    InitArray,
    /// `init_array_ptr(n, p)`: the same with a pointer.
    InitArrayPtr,
}

#[derive(Debug)]
pub enum Instr {
    /// Copy (a load and a store).
    Mov(Reg, Opd),
    /// `add`/`sub`/`mul` without `nsw`/`nuw`: wraps.
    Bin(Arith, Reg, Opd, Opd),
    /// `llvm.{sadd,ssub,smul}.with.overflow.iW`: the first register gets the
    /// wrapped result, the second `1` on signed overflow and `0` otherwise
    /// (`extractvalue` + `zext`).
    BinOvf(Arith, Reg, Reg, Opd, Opd),
    /// `sdiv`: undefined if the divisor is `0`, or for `MIN / -1`.
    SDiv(Reg, Opd, Opd),
    /// `icmp` + `zext`: `1` or `0`.
    Cmp(Pred, Reg, Opd, Opd),
    /// `icmp ne 0` + `select`.
    Select(Reg, Opd, Opd, Opd),
    /// `icmp ne 0` + `br` to a block that calls the runtime's
    /// `noreturn` error handler with this fault, or on to the rest of the
    /// block.
    Guard(Opd, Fault),
    /// Copy a pointer.
    PMov(Reg, POpd),
    /// `icmp eq ptr` + `zext`: `1` if both are `null` or both point to the
    /// same object, `0` otherwise.
    PtrEq(Reg, POpd, POpd),
    /// `getelementptr inbounds i8` + `load iW`: the integer in the word at
    /// the byte offset the second operand gives, in the object the pointer
    /// operand points to.  Undefined if there is no such word, or if it
    /// holds a pointer.
    Load(Reg, POpd, Opd),
    /// The same with `load ptr`: undefined if there is no such word, or if
    /// it holds an integer.
    PLoad(Reg, POpd, Opd),
    /// `getelementptr inbounds i8` + `store iW` to the word at that byte
    /// offset: undefined if there is no such word.
    Store(POpd, Opd, Opd),
    /// The same with `store ptr`.
    PStore(POpd, Opd, POpd),
    /// `call` of a runtime function on the operands, its result, if it has
    /// one, stored to the register given, if any.  Undefined if the
    /// operands or the register do not have the sorts of the function's
    /// parameters and result.  The function may end the program: `exit`,
    /// a fault of its own (the runtime's error handler is `noreturn`), or
    /// no room for the object it allocates.
    Call(Option<LDst>, LRt, Vec<LArg>),
}

/// Result of running instructions.  The ends of the program keep the
/// outside world, so the events before them are observable.
pub enum LRes {
    Ok(LState),
    Fault(Fault, World),
    /// `exit(code)`.
    Exit(int, World),
    /// The runtime had no room for an object.
    OutOfMemory(World),
    /// Undefined behaviour: code generation must never get here.
    UB,
}

pub open spec fn opd_val(o: Opd, st: LState, w: Width) -> int {
    match o {
        Opd::Reg(r) => read_reg(st, r, w),
        Opd::Imm(c) => wrap(c as int, w),
    }
}

pub open spec fn popd_val(p: POpd, st: LState) -> Ptr {
    match p {
        POpd::Reg(r) => read_preg(st, r),
        POpd::Null => Ptr::Null,
        POpd::Str(k) => Ptr::Ref(k as nat),
    }
}

pub open spec fn arith(op: Arith, a: int, b: int) -> int {
    match op {
        Arith::Add => a + b,
        Arith::Sub => a - b,
        Arith::Mul => a * b,
    }
}

pub open spec fn pred(p: Pred, a: int, b: int) -> bool {
    match p {
        Pred::Slt => a < b,
        Pred::Sle => a <= b,
        Pred::Eq => a == b,
        Pred::Ne => a != b,
    }
}

/// What the word at byte offset `off` of the object `p` points to holds;
/// `None` if there is no such word.
pub open spec fn load_word(st: LState, p: POpd, off: Opd, w: Width) -> Option<
    Val,
> {
    match word_at(st.heap, popd_val(p, st), opd_val(off, st, w), w) {
        Some(l) => read_loc(st.heap, l),
        None => None,
    }
}

/// Write `v` to the word at byte offset `off` of the object `p` points to;
/// undefined if there is no such word.
pub open spec fn store_word(
    st: LState,
    p: POpd,
    off: Opd,
    v: Val,
    w: Width,
) -> LRes {
    match word_at(st.heap, popd_val(p, st), opd_val(off, st, w), w) {
        Some(l) => LRes::Ok(with_heap(st, write_loc(st.heap, l, v))),
        None => LRes::UB,
    }
}

// ----- calls --------------------------------------------------------------

pub open spec fn larg_val(a: LArg, st: LState, w: Width) -> Val {
    match a {
        LArg::Int(o) => Val::Int(opd_val(o, st, w)),
        LArg::Ptr(p) => Val::Ptr(popd_val(p, st)),
    }
}

pub open spec fn larg_sort(a: LArg) -> Sort {
    match a {
        LArg::Int(_) => Sort::Int,
        LArg::Ptr(_) => Sort::Ptr,
    }
}

/// The values of the operands `os`.
pub open spec fn larg_vals(os: Seq<LArg>, st: LState, w: Width) -> Seq<Val> {
    os.map_values(|a: LArg| larg_val(a, st, w))
}

pub open spec fn larg_sorts(os: Seq<LArg>) -> Seq<Sort> {
    os.map_values(|a: LArg| larg_sort(a))
}

/// The sorts of `f`'s parameters, as its declaration gives them.
pub open spec fn lrt_params(f: LRt) -> Seq<Sort> {
    match f {
        LRt::Sys(g) => rt_params(Rt::Sys(g)),
        LRt::Lib(g) => rt_params(Rt::Lib(g)),
        LRt::AllocRecord => seq![Sort::Int],
        LRt::InitArray => seq![Sort::Int, Sort::Int],
        LRt::InitArrayPtr => seq![Sort::Int, Sort::Ptr],
    }
}

/// Word `i` of a new block `b` of `alloc_record` before the caller writes
/// it: unspecified, so the proofs hold whatever the runtime leaves there.
pub uninterp spec fn junk(b: Block, i: int) -> Val;

/// The block `alloc_record(n)` makes at `b`.
pub open spec fn fresh_words(b: Block, n: nat) -> Obj {
    Obj::Words(Seq::new(n, |i: int| junk(b, i)))
}

/// An array of `n` copies of `v`, as the heap lays it out: its length
/// first.
pub open spec fn array_words(n: int, v: Val) -> Obj {
    Obj::Words(seq![Val::Int(n)] + copies(n, v))
}

/// What runtime function `f` does on the values `vs`, the heap `h` and the
/// outside world `wd`.  For `Sys` and `Lib` it is the IR's specification
/// (`rt_call`).  This is part of the trusted base: the runtime implements
/// it.
pub open spec fn lrt_call(
    f: LRt,
    vs: Seq<Val>,
    h: Heap,
    wd: World,
    w: Width,
) -> RtRes {
    let n = int_arg(vs, 0);
    match f {
        LRt::Sys(g) => rt_call(Rt::Sys(g), vs, h, wd, w),
        LRt::Lib(g) => rt_call(Rt::Lib(g), vs, h, wd, w),
        LRt::AllocRecord => if n < 0 {
            RtRes::Fault(Fault::NegativeSize, wd)
        } else {
            ret_new(fresh_words(h.next, n as nat), h, wd)
        },
        LRt::InitArray => if n < 0 {
            RtRes::Fault(Fault::NegativeSize, wd)
        } else {
            ret_new(array_words(n, Val::Int(int_arg(vs, 1))), h, wd)
        },
        LRt::InitArrayPtr => if n < 0 {
            RtRes::Fault(Fault::NegativeSize, wd)
        } else {
            ret_new(array_words(n, Val::Ptr(ptr_arg(vs, 1))), h, wd)
        },
    }
}

/// The bytes an object takes in the heap: a string its length word and
/// its characters, an object of words a word each, but at least one, so
/// that an empty record has an address of its own.
pub open spec fn obj_bytes(o: Obj, w: Width) -> int {
    match o {
        Obj::Bytes(s) => word_bytes(w) + s.len(),
        Obj::Words(ws) => if ws.len() == 0 {
            word_bytes(w)
        } else {
            ws.len() * word_bytes(w)
        },
    }
}

/// The bytes a call allocated, which took the heap from `h` to `h2`: those
/// of the block it made, if any.
pub open spec fn new_bytes(h: Heap, h2: Heap, w: Width) -> int {
    if h2.next > h.next {
        obj_bytes(h2.blocks[h.next], w)
    } else {
        0
    }
}

/// A call's result `r` to the register `d` names, if any: undefined if it
/// is not of the register's sort.
pub open spec fn put(st: LState, d: Option<LDst>, r: Option<Val>) -> LRes {
    match d {
        None => LRes::Ok(st),
        Some(LDst::Int(x)) => match r {
            Some(Val::Int(v)) => LRes::Ok(set_reg(st, x, v)),
            _ => LRes::UB,
        },
        Some(LDst::Ptr(x)) => match r {
            Some(Val::Ptr(p)) => LRes::Ok(set_preg(st, x, p)),
            _ => LRes::UB,
        },
    }
}

/// How the runtime ends a call: it returns, maybe with a value, leaving
/// the heap, the world and the room as given, or it ends the program.
pub enum RtOut {
    Ret(Option<Val>, Heap, World, nat),
    Fault(Fault, World),
    Exit(int, World),
    /// No room for the object the function makes.
    OutOfMemory(World),
}

/// **The runtime's contract**: what runtime function `f` does to the
/// values `vs` of its operands, the heap `h`, the world `wd` and the
/// `room` bytes left.  It is `lrt_call`, with the bytes of the object it
/// makes, if any, taken from the room, or `OutOfMemory` if there are not
/// enough.  Code generation trusts it (`call_step`); the runtime library
/// implements it (`RUNTIME_SPEC.md`).
pub open spec fn rt_contract(
    f: LRt,
    vs: Seq<Val>,
    h: Heap,
    wd: World,
    room: nat,
    w: Width,
) -> RtOut {
    match lrt_call(f, vs, h, wd, w) {
        RtRes::Ret(r, h2, wd2) => {
            let sz = new_bytes(h, h2, w);
            if sz > room {
                RtOut::OutOfMemory(wd2)
            } else {
                RtOut::Ret(r, h2, wd2, (room - sz) as nat)
            }
        },
        RtRes::Fault(e, wd2) => RtOut::Fault(e, wd2),
        RtRes::Exit(c, wd2) => RtOut::Exit(c, wd2),
    }
}

/// `st` with the heap, the world and the room a call leaves.
pub open spec fn after_call(
    st: LState,
    h: Heap,
    wd: World,
    room: nat,
) -> LState {
    LState { ints: st.ints, ptrs: st.ptrs, heap: h, world: wd, room }
}

/// `call` of `f` on the operands `args`, its result to `d`: the runtime's
/// contract on the operands' values, the heap, the world and the room.
///
/// Opaque, as `word_at` is, so that proofs about other instructions do not
/// reason about the runtime: `step` mentions it.
#[verifier::opaque]
pub open spec fn call_step(
    d: Option<LDst>,
    f: LRt,
    args: Seq<LArg>,
    st: LState,
    w: Width,
) -> LRes {
    if larg_sorts(args) != lrt_params(f) {
        LRes::UB
    } else {
        let vs = larg_vals(args, st, w);
        match rt_contract(f, vs, st.heap, st.world, st.room, w) {
            RtOut::Ret(r, h2, wd, room2) => {
                put(after_call(st, h2, wd, room2), d, r)
            },
            RtOut::Fault(e, wd) => LRes::Fault(e, wd),
            RtOut::Exit(c, wd) => LRes::Exit(c, wd),
            RtOut::OutOfMemory(wd) => LRes::OutOfMemory(wd),
        }
    }
}

// ----- one instruction ------------------------------------------------------

pub open spec fn step(i: Instr, st: LState, w: Width) -> LRes {
    match i {
        Instr::Mov(d, a) => LRes::Ok(set_reg(st, d, opd_val(a, st, w))),
        Instr::Bin(op, d, a, b) => {
            let r = arith(op, opd_val(a, st, w), opd_val(b, st, w));
            LRes::Ok(set_reg(st, d, wrap(r, w)))
        },
        Instr::BinOvf(op, d, ov, a, b) => {
            let r = arith(op, opd_val(a, st, w), opd_val(b, st, w));
            let st1 = set_reg(st, d, wrap(r, w));
            LRes::Ok(set_reg(st1, ov, bool_val(!in_range(r, w))))
        },
        Instr::SDiv(d, a, b) => {
            let (x, y) = (opd_val(a, st, w), opd_val(b, st, w));
            if y == 0 || (x == min_int(w) && y == -1) {
                LRes::UB
            } else {
                LRes::Ok(set_reg(st, d, trunc_div(x, y)))
            }
        },
        Instr::Cmp(p, d, a, b) => {
            let v = bool_val(pred(p, opd_val(a, st, w), opd_val(b, st, w)));
            LRes::Ok(set_reg(st, d, v))
        },
        Instr::Select(d, c, a, b) => {
            let v = if opd_val(c, st, w) != 0 {
                opd_val(a, st, w)
            } else {
                opd_val(b, st, w)
            };
            LRes::Ok(set_reg(st, d, v))
        },
        Instr::Guard(c, f) => if opd_val(c, st, w) != 0 {
            LRes::Fault(f, st.world)
        } else {
            LRes::Ok(st)
        },
        Instr::PMov(d, p) => LRes::Ok(set_preg(st, d, popd_val(p, st))),
        Instr::PtrEq(d, p, q) => {
            let v = bool_val(popd_val(p, st) == popd_val(q, st));
            LRes::Ok(set_reg(st, d, v))
        },
        Instr::Load(d, p, off) => match load_word(st, p, off, w) {
            Some(Val::Int(v)) => LRes::Ok(set_reg(st, d, wrap(v, w))),
            _ => LRes::UB,
        },
        Instr::PLoad(d, p, off) => match load_word(st, p, off, w) {
            Some(Val::Ptr(x)) => LRes::Ok(set_preg(st, d, x)),
            _ => LRes::UB,
        },
        Instr::Store(p, off, v) => {
            store_word(st, p, off, Val::Int(opd_val(v, st, w)), w)
        },
        Instr::PStore(p, off, v) => {
            store_word(st, p, off, Val::Ptr(popd_val(v, st)), w)
        },
        Instr::Call(d, f, args) => call_step(d, f, args@, st, w),
    }
}

/// Run a straight-line sequence of instructions.
pub open spec fn run(is: Seq<Instr>, st: LState, w: Width) -> LRes
    decreases is.len(),
{
    if is.len() == 0 {
        LRes::Ok(st)
    } else {
        match step(is[0], st, w) {
            LRes::Ok(st1) => run(is.drop_first(), st1, w),
            r => r,
        }
    }
}

pub proof fn lemma_run_append(
    a: Seq<Instr>,
    b: Seq<Instr>,
    st: LState,
    w: Width,
)
    ensures
        run(a + b, st, w) == match run(a, st, w) {
            LRes::Ok(st1) => run(b, st1, w),
            r => r,
        },
    decreases a.len(),
{
    if a.len() == 0 {
        assert(a + b =~= b);
    } else {
        assert((a + b).drop_first() =~= a.drop_first() + b);
        match step(a[0], st, w) {
            LRes::Ok(st1) => lemma_run_append(a.drop_first(), b, st1, w),
            _ => {},
        }
    }
}

pub proof fn lemma_run_one(i: Instr, st: LState, w: Width)
    ensures
        run(seq![i], st, w) == step(i, st, w),
{
    reveal_with_fuel(run, 2);
    assert(seq![i].drop_first() =~= Seq::<Instr>::empty());
}

/// The instructions of `is` from position `k` on.
pub open spec fn from(is: Seq<Instr>, k: int) -> Seq<Instr> {
    is.subrange(k, is.len() as int)
}

/// Running `is` from position `k` is running instruction `k`, then the
/// rest.
pub proof fn lemma_run_from(is: Seq<Instr>, k: int, st: LState, w: Width)
    requires
        0 <= k < is.len(),
    ensures
        run(from(is, k), st, w) == match step(is[k], st, w) {
            LRes::Ok(st1) => run(from(is, k + 1), st1, w),
            r => r,
        },
{
    assert(from(is, k)[0] == is[k]);
    assert(from(is, k).drop_first() =~= from(is, k + 1));
}

/// All of `is` is `is` from position `0`, and nothing is left at the end.
pub proof fn lemma_from_ends(is: Seq<Instr>, st: LState, w: Width)
    ensures
        from(is, 0) == is,
        run(from(is, is.len() as int), st, w) == LRes::Ok(st),
{
    assert(from(is, 0) =~= is);
    assert(from(is, is.len() as int) =~= Seq::<Instr>::empty());
}

// ===== keeping registers ================================================

/// `b` reads as `a` from every register below `n`, integer or pointer, and
/// has the same heap, world and room.
pub open spec fn same_below(a: LState, b: LState, n: Reg, w: Width) -> bool {
    &&& forall|r: Reg|
        r < n ==> #[trigger] read_reg(a, r, w) == read_reg(b, r, w)
    &&& forall|r: Reg| r < n ==> #[trigger] read_preg(a, r) == read_preg(b, r)
    &&& b.heap == a.heap
    &&& b.world == a.world
    &&& b.room == a.room
}

pub proof fn lemma_same_refl(a: LState, n: Reg, w: Width)
    ensures
        same_below(a, a, n, w),
{
}

pub proof fn lemma_same_trans(
    a: LState,
    b: LState,
    c: LState,
    n: Reg,
    w: Width,
)
    requires
        same_below(a, b, n, w),
        same_below(b, c, n, w),
    ensures
        same_below(a, c, n, w),
{
    assert forall|r: Reg| r < n implies #[trigger] read_reg(a, r, w)
        == read_reg(c, r, w) by {
        assert(read_reg(b, r, w) == read_reg(c, r, w));
    }
    assert forall|r: Reg| r < n implies #[trigger] read_preg(a, r)
        == read_preg(c, r) by {
        assert(read_preg(b, r) == read_preg(c, r));
    }
}

pub proof fn lemma_same_mono(a: LState, b: LState, n: Reg, m: Reg, w: Width)
    requires
        same_below(a, b, n, w),
        m <= n,
    ensures
        same_below(a, b, m, w),
{
}

// ===== control-flow graphs and functions ================================

/// A basic block: its index in the function's blocks.
pub type Label = u32;

/// How a basic block ends.
#[derive(Debug)]
pub enum Term {
    /// `br label %l`.
    Br(Label),
    /// `icmp ne 0` + `br i1`: to the first block if the operand is
    /// non-zero, to the second otherwise.
    CondBr(Opd, Label, Label),
    /// `call` of function `k` of the program on the operands, its result
    /// stored to the register given, if any, then `br` to the label.
    /// Undefined if there is no function `k`, or if the operands do not
    /// have the sorts of its parameters.
    Call(Option<LDst>, u32, Vec<LArg>, Label),
    /// `ret`: the end of the function.
    Ret,
}

/// Straight-line instructions, then a terminator.  (A `Guard` is in the
/// middle of a block here; the emitter splits the block there.)
#[derive(Debug)]
pub struct BasicBlock {
    pub instrs: Vec<Instr>,
    pub term: Term,
}

/// A function: its blocks, from block `0`; the registers its parameters
/// go to; and the operand its result is in when a block returns.  Its
/// temporaries are the registers below `base`.
#[derive(Debug)]
pub struct LFun {
    pub blocks: Vec<BasicBlock>,
    pub params: Vec<LDst>,
    pub result: LArg,
    pub base: Reg,
}

/// How a run of a control-flow graph ends.
pub enum CRes {
    /// `ret`, in this state, with this much fuel left.
    Ret(LState, nat),
    Fault(Fault, World),
    /// `exit(code)`.
    Exit(int, World),
    /// The runtime had no room for an object.
    OutOfMemory(World),
    /// Undefined behaviour: code generation must never get here.
    UB,
    /// Out of fuel, in this world.
    Timeout(World),
}

/// The block a terminator jumps to.
pub open spec fn target(t: Term, st: LState, w: Width) -> Label {
    match t {
        Term::Br(l) => l,
        Term::CondBr(c, l1, l2) => if opd_val(c, st, w) != 0 {
            l1
        } else {
            l2
        },
        Term::Call(_, _, _, l) => l,
        Term::Ret => 0,
    }
}

pub open spec fn ldst_sort(d: LDst) -> Sort {
    match d {
        LDst::Int(_) => Sort::Int,
        LDst::Ptr(_) => Sort::Ptr,
    }
}

pub open spec fn ldst_sorts(ds: Seq<LDst>) -> Seq<Sort> {
    ds.map_values(|d: LDst| ldst_sort(d))
}

/// Assign `v` to the register `d` names; a value of the other sort assigns
/// `0` or `null` (a call checks the sorts first).
pub open spec fn lassign(st: LState, d: LDst, v: Val) -> LState {
    match d {
        LDst::Int(r) => set_reg(st, r, as_int(Some(v))),
        LDst::Ptr(r) => set_preg(st, r, as_ptr(Some(v))),
    }
}

/// Bind the parameters `ps` to the values `vs`, in order.
pub open spec fn lbind(ps: Seq<LDst>, vs: Seq<Val>, st: LState) -> LState
    decreases ps.len(),
{
    if ps.len() == 0 || vs.len() == 0 {
        st
    } else {
        lbind(ps.drop_first(), vs.drop_first(), lassign(st, ps[0], vs[0]))
    }
}

/// No register set, and the heap, the world and the room of `st`.
pub open spec fn fresh_regs(st: LState) -> LState {
    LState {
        ints: Map::empty(),
        ptrs: Map::empty(),
        heap: st.heap,
        world: st.world,
        room: st.room,
    }
}

/// The state a call of `f` on the values `vs` starts in, called from the
/// state `st`: a new activation, whose registers all read as `0` or
/// `null` (code generation clears its slots on entry) but for the
/// parameters, with the caller's heap, world and room.  The caller's
/// registers are not in it, and are as they were when the call returns.
pub open spec fn lentry(f: LFun, vs: Seq<Val>, st: LState) -> LState {
    lbind(f.params@, vs, fresh_regs(st))
}

/// The fuel a run goes on with after a call that returned with `left`
/// fuel: `left`, which is never more than `fuel - 1` (`lemma_ret_left`); the
/// bound only makes it plain that `run_cfg` terminates.
pub open spec fn after_fuel(left: nat, fuel: nat) -> nat {
    if left + 1 < fuel {
        left
    } else {
        (fuel - 1) as nat
    }
}

/// Run the blocks `bs` from block `l`, the functions of the program being
/// `fs`.  Every jump and every call uses one unit of fuel, and so does
/// every jump and call of the callee: the fuel is the number of them in the
/// whole run.  A jump to a block that does not exist is undefined.
pub open spec fn run_cfg(
    fs: Seq<LFun>,
    bs: Seq<BasicBlock>,
    l: Label,
    st: LState,
    fuel: nat,
    w: Width,
) -> CRes
    decreases fuel,
{
    if l as int >= bs.len() {
        CRes::UB
    } else {
        let b = bs[l as int];
        match run(b.instrs@, st, w) {
            LRes::Ok(st1) => match b.term {
                Term::Ret => CRes::Ret(st1, fuel),
                Term::Call(d, k, args, next) => if fuel == 0 {
                    CRes::Timeout(st1.world)
                } else if k as int >= fs.len() || larg_sorts(args@)
                    != ldst_sorts(fs[k as int].params@) {
                    CRes::UB
                } else {
                    let f = fs[k as int];
                    let entry = lentry(f, larg_vals(args@, st1, w), st1);
                    let g = (fuel - 1) as nat;
                    match run_cfg(fs, f.blocks@, 0, entry, g, w) {
                        CRes::Ret(sc, left) => {
                            // back in the caller's registers, with the
                            // callee's heap, world and room
                            let back = after_call(
                                st1,
                                sc.heap,
                                sc.world,
                                sc.room,
                            );
                            let res = Some(larg_val(f.result, sc, w));
                            match put(back, d, res) {
                                LRes::Ok(st2) => {
                                    let g2 = after_fuel(left, fuel);
                                    run_cfg(fs, bs, next, st2, g2, w)
                                },
                                _ => CRes::UB,
                            }
                        },
                        r => r,
                    }
                },
                _ => if fuel == 0 {
                    CRes::Timeout(st1.world)
                } else {
                    let l2 = target(b.term, st1, w);
                    run_cfg(fs, bs, l2, st1, (fuel - 1) as nat, w)
                },
            },
            LRes::Fault(f, wd) => CRes::Fault(f, wd),
            LRes::Exit(c, wd) => CRes::Exit(c, wd),
            LRes::OutOfMemory(wd) => CRes::OutOfMemory(wd),
            LRes::UB => CRes::UB,
        }
    }
}

/// `r` with `d` more fuel left, if it returned.
pub open spec fn cres_shift(r: CRes, d: nat) -> CRes {
    match r {
        CRes::Ret(st, left) => CRes::Ret(st, left + d),
        _ => r,
    }
}

/// A run that returns has at most the fuel it started with left.
pub proof fn lemma_ret_left(
    fs: Seq<LFun>,
    bs: Seq<BasicBlock>,
    l: Label,
    st: LState,
    fuel: nat,
    w: Width,
)
    ensures
        run_cfg(fs, bs, l, st, fuel, w) matches CRes::Ret(_, left) ==> left
            <= fuel,
    decreases fuel,
{
    if (l as int) < bs.len() && fuel > 0 {
        let b = bs[l as int];
        if let LRes::Ok(st1) = run(b.instrs@, st, w) {
            match b.term {
                Term::Ret => {},
                Term::Call(d, k, args, next) => {
                    if (k as int) < fs.len() {
                        let f = fs[k as int];
                        let entry = lentry(f, larg_vals(args@, st1, w), st1);
                        let g = (fuel - 1) as nat;
                        if let CRes::Ret(sc, left) = run_cfg(
                            fs,
                            f.blocks@,
                            0,
                            entry,
                            g,
                            w,
                        ) {
                            let (h, wd) = (sc.heap, sc.world);
                            let back = after_call(st1, h, wd, sc.room);
                            let r = Some(larg_val(f.result, sc, w));
                            if let LRes::Ok(st2) = put(back, d, r) {
                                let g2 = after_fuel(left, fuel);
                                lemma_ret_left(fs, bs, next, st2, g2, w);
                            }
                        }
                    }
                },
                _ => {
                    let l2 = target(b.term, st1, w);
                    lemma_ret_left(fs, bs, l2, st1, (fuel - 1) as nat, w);
                },
            }
        }
    }
}

/// More fuel changes nothing once a run has ended, but for the fuel left
/// when it returns.
pub proof fn lemma_run_cfg_mono(
    fs: Seq<LFun>,
    bs: Seq<BasicBlock>,
    l: Label,
    st: LState,
    f1: nat,
    f2: nat,
    w: Width,
)
    requires
        f1 <= f2,
        !(run_cfg(fs, bs, l, st, f1, w) is Timeout),
    ensures
        run_cfg(fs, bs, l, st, f2, w) == cres_shift(
            run_cfg(fs, bs, l, st, f1, w),
            (f2 - f1) as nat,
        ),
    decreases f1,
{
    if (l as int) < bs.len() {
        let b = bs[l as int];
        if let LRes::Ok(st1) = run(b.instrs@, st, w) {
            match b.term {
                Term::Ret => {},
                Term::Call(d, k, args, next) => {
                    if f1 > 0 && (k as int) < fs.len() && larg_sorts(args@)
                        == ldst_sorts(fs[k as int].params@) {
                        let f = fs[k as int];
                        let entry = lentry(f, larg_vals(args@, st1, w), st1);
                        let (g1, g2) = ((f1 - 1) as nat, (f2 - 1) as nat);
                        let c1 = run_cfg(fs, f.blocks@, 0, entry, g1, w);
                        if !(c1 is Timeout) {
                            // { the callee ends the same way, with more left }
                            let fb = f.blocks@;
                            lemma_run_cfg_mono(fs, fb, 0, entry, g1, g2, w);
                            if let CRes::Ret(sc, left) = c1 {
                                lemma_ret_left(fs, f.blocks@, 0, entry, g1, w);
                                let (h, wd) = (sc.heap, sc.world);
                                let back = after_call(st1, h, wd, sc.room);
                                let r = Some(larg_val(f.result, sc, w));
                                if let LRes::Ok(st2) = put(back, d, r) {
                                    // { the rest goes on with left, or with
                                    //   left + (f2 - f1) }
                                    let h2 = left + (f2 - f1);
                                    assert(after_fuel(left, f1) == left);
                                    assert(after_fuel(h2 as nat, f2) == h2);
                                    lemma_run_cfg_mono(
                                        fs,
                                        bs,
                                        next,
                                        st2,
                                        left,
                                        h2 as nat,
                                        w,
                                    );
                                }
                            }
                        }
                    }
                },
                _ => {
                    if f1 > 0 {
                        let l2 = target(b.term, st1, w);
                        let (g1, g2) = ((f1 - 1) as nat, (f2 - 1) as nat);
                        lemma_run_cfg_mono(fs, bs, l2, st1, g1, g2, w);
                    }
                },
            }
        }
    }
}

// ===== events only grow =================================================

/// The events at the end of a run of instructions: those of its state or
/// its world; none for undefined behaviour.
pub open spec fn lres_events(r: LRes) -> Seq<Event> {
    match r {
        LRes::Ok(st) => st.world.events,
        LRes::Fault(_, wd) => wd.events,
        LRes::Exit(_, wd) => wd.events,
        LRes::OutOfMemory(wd) => wd.events,
        LRes::UB => Seq::empty(),
    }
}

/// The events at the end of a run of a control-flow graph, as for
/// `lres_events`; a run that ran out of fuel has the events so far.
pub open spec fn cres_events(r: CRes) -> Seq<Event> {
    match r {
        CRes::Ret(st, _) => st.world.events,
        CRes::Fault(_, wd) => wd.events,
        CRes::Exit(_, wd) => wd.events,
        CRes::OutOfMemory(wd) => wd.events,
        CRes::Timeout(wd) => wd.events,
        CRes::UB => Seq::empty(),
    }
}

/// A call only adds events: the runtime adds at most one, and the result
/// goes to a register.
proof fn lemma_call_events(
    d: Option<LDst>,
    f: LRt,
    args: Seq<LArg>,
    st: LState,
    w: Width,
)
    ensures
        !(call_step(d, f, args, st, w) is UB) ==> prefix(
            st.world.events,
            lres_events(call_step(d, f, args, st, w)),
        ),
{
    reveal(call_step);
    reveal(set_reg);
    reveal(set_preg);
    let vs = larg_vals(args, st, w);
    match f {
        LRt::Sys(g) => lemma_rt_events(Rt::Sys(g), vs, st.heap, st.world, w),
        LRt::Lib(g) => lemma_rt_events(Rt::Lib(g), vs, st.heap, st.world, w),
        _ => {},
    }
}

/// An instruction only adds events: only a call adds any.
pub proof fn lemma_step_events(i: Instr, st: LState, w: Width)
    ensures
        !(step(i, st, w) is UB) ==> prefix(
            st.world.events,
            lres_events(step(i, st, w)),
        ),
{
    reveal(set_reg);
    reveal(set_preg);
    if let Instr::Call(d, f, args) = i {
        lemma_call_events(d, f, args@, st, w);
    }
}

/// A run of instructions only adds events.
pub proof fn lemma_run_events(is: Seq<Instr>, st: LState, w: Width)
    ensures
        !(run(is, st, w) is UB) ==> prefix(
            st.world.events,
            lres_events(run(is, st, w)),
        ),
    decreases is.len(),
{
    if is.len() > 0 {
        lemma_step_events(is[0], st, w);
        if let LRes::Ok(st1) = step(is[0], st, w) {
            let rest = run(is.drop_first(), st1, w);
            lemma_run_events(is.drop_first(), st1, w);
            if !(rest is UB) {
                let (e0, e1) = (st.world.events, st1.world.events);
                lemma_prefix_trans(e0, e1, lres_events(rest));
            }
        }
    }
}

/// Putting a call's result into a register leaves the world as it is.
pub proof fn lemma_put_world(st: LState, d: Option<LDst>, r: Option<Val>)
    ensures
        put(st, d, r) matches LRes::Ok(st2) ==> st2.world == st.world,
{
    reveal(set_reg);
    reveal(set_preg);
}

/// A run of a control-flow graph only adds events: its end, whatever it
/// is, has the events it started with first.
pub proof fn lemma_run_cfg_events(
    fs: Seq<LFun>,
    bs: Seq<BasicBlock>,
    l: Label,
    st: LState,
    fuel: nat,
    w: Width,
)
    ensures
        !(run_cfg(fs, bs, l, st, fuel, w) is UB) ==> prefix(
            st.world.events,
            cres_events(run_cfg(fs, bs, l, st, fuel, w)),
        ),
    decreases fuel,
{
    if (l as int) < bs.len() {
        let b = bs[l as int];
        lemma_run_events(b.instrs@, st, w);
        if let LRes::Ok(st1) = run(b.instrs@, st, w) {
            let e0 = st.world.events;
            if fuel > 0 {
                match b.term {
                    Term::Ret => {},
                    Term::Call(d, k, args, next) => {
                        if (k as int) < fs.len() {
                            lemma_fun_call_events(
                                fs, d, k, args, next, bs, st1, fuel, w,
                            );
                            let rest = run_cfg(fs, bs, l, st, fuel, w);
                            if !(rest is UB) {
                                let e1 = st1.world.events;
                                lemma_prefix_trans(e0, e1, cres_events(rest));
                            }
                        }
                    },
                    _ => {
                        let l2 = target(b.term, st1, w);
                        let f1 = (fuel - 1) as nat;
                        let rest = run_cfg(fs, bs, l2, st1, f1, w);
                        lemma_run_cfg_events(fs, bs, l2, st1, f1, w);
                        if !(rest is UB) {
                            let e1 = st1.world.events;
                            lemma_prefix_trans(e0, e1, cres_events(rest));
                        }
                    },
                }
            }
        }
    }
}

/// The run of a call from the block's state `st1`, with fuel `fuel > 0`,
/// only adds events: those of the callee, then those of the rest.
proof fn lemma_fun_call_events(
    fs: Seq<LFun>,
    d: Option<LDst>,
    k: u32,
    args: Vec<LArg>,
    next: Label,
    bs: Seq<BasicBlock>,
    st1: LState,
    fuel: nat,
    w: Width,
)
    requires
        fuel > 0,
        (k as int) < fs.len(),
    ensures
        ({
            let f = fs[k as int];
            let entry = lentry(f, larg_vals(args@, st1, w), st1);
            let c = run_cfg(fs, f.blocks@, 0, entry, (fuel - 1) as nat, w);
            let whole = match c {
                CRes::Ret(sc, left) => {
                    let back = after_call(st1, sc.heap, sc.world, sc.room);
                    match put(back, d, Some(larg_val(f.result, sc, w))) {
                        LRes::Ok(st2) => run_cfg(
                            fs,
                            bs,
                            next,
                            st2,
                            after_fuel(left, fuel),
                            w,
                        ),
                        _ => CRes::UB,
                    }
                },
                r => r,
            };
            !(whole is UB) ==> prefix(st1.world.events, cres_events(whole))
        }),
    decreases fuel, 0nat,
{
    let f = fs[k as int];
    let entry = lentry(f, larg_vals(args@, st1, w), st1);
    lemma_lentry_frame(f, larg_vals(args@, st1, w), st1);
    let g = (fuel - 1) as nat;
    let c = run_cfg(fs, f.blocks@, 0, entry, g, w);
    lemma_run_cfg_events(fs, f.blocks@, 0, entry, g, w);
    if let CRes::Ret(sc, left) = c {
        let back = after_call(st1, sc.heap, sc.world, sc.room);
        let r = Some(larg_val(f.result, sc, w));
        lemma_put_world(back, d, r);
        if let LRes::Ok(st2) = put(back, d, r) {
            let g2 = after_fuel(left, fuel);
            lemma_run_cfg_events(fs, bs, next, st2, g2, w);
            let rest = run_cfg(fs, bs, next, st2, g2, w);
            if !(rest is UB) {
                let (e1, e2) = (st1.world.events, sc.world.events);
                lemma_prefix_trans(e1, e2, cres_events(rest));
            }
        }
    }
}

/// A call starts with the caller's heap, world and room.
pub proof fn lemma_lentry_frame(f: LFun, vs: Seq<Val>, st: LState)
    ensures
        lentry(f, vs, st).world == st.world,
        lentry(f, vs, st).heap == st.heap,
        lentry(f, vs, st).room == st.room,
{
    lemma_bind_frame(f.params@, vs, fresh_regs(st));
}

/// Binding parameters changes only registers.
pub proof fn lemma_bind_frame(ps: Seq<LDst>, vs: Seq<Val>, st: LState)
    ensures
        lbind(ps, vs, st).world == st.world,
        lbind(ps, vs, st).heap == st.heap,
        lbind(ps, vs, st).room == st.room,
    decreases ps.len(),
{
    reveal(set_reg);
    reveal(set_preg);
    if ps.len() > 0 && vs.len() > 0 {
        let st1 = lassign(st, ps[0], vs[0]);
        lemma_bind_frame(ps.drop_first(), vs.drop_first(), st1);
    }
}

/// With more fuel, a run of a control-flow graph gets at least as far:
/// the events it ends with extend those it ended with before.
pub proof fn lemma_run_cfg_events_mono(
    fs: Seq<LFun>,
    bs: Seq<BasicBlock>,
    l: Label,
    st: LState,
    f1: nat,
    f2: nat,
    w: Width,
)
    requires
        f1 <= f2,
        !(run_cfg(fs, bs, l, st, f2, w) is UB),
    ensures
        prefix(
            cres_events(run_cfg(fs, bs, l, st, f1, w)),
            cres_events(run_cfg(fs, bs, l, st, f2, w)),
        ),
    decreases f1,
{
    if (l as int) < bs.len() {
        let b = bs[l as int];
        if let LRes::Ok(st1) = run(b.instrs@, st, w) {
            match b.term {
                Term::Ret => {},
                Term::Call(d, k, args, next) => {
                    if (k as int) < fs.len() && f2 > 0 {
                        if f1 == 0 {
                            // { out of fuel at the call, in st1 }; with f2
                            // the run goes on from st1
                            lemma_fun_call_events(
                                fs, d, k, args, next, bs, st1, f2, w,
                            );
                        } else {
                            lemma_fun_call_events_mono(
                                fs, d, k, args, next, bs, st1, f1, f2, w,
                            );
                        }
                    }
                },
                _ => {
                    let l2 = target(b.term, st1, w);
                    if f1 == 0 {
                        // { out of fuel at the jump, in st1 }; with f2 the
                        // run goes on from st1, or stops there too
                        if f2 > 0 {
                            let g2 = (f2 - 1) as nat;
                            lemma_run_cfg_events(fs, bs, l2, st1, g2, w);
                        }
                    } else {
                        let (g1, g2) = ((f1 - 1) as nat, (f2 - 1) as nat);
                        lemma_run_cfg_events_mono(fs, bs, l2, st1, g1, g2, w);
                    }
                },
            }
        }
    }
}

/// The same for a call from `st1`, with fuel `0 < f1 <= f2`.
proof fn lemma_fun_call_events_mono(
    fs: Seq<LFun>,
    d: Option<LDst>,
    k: u32,
    args: Vec<LArg>,
    next: Label,
    bs: Seq<BasicBlock>,
    st1: LState,
    f1: nat,
    f2: nat,
    w: Width,
)
    requires
        0 < f1 <= f2,
        (k as int) < fs.len(),
        ({
            let f = fs[k as int];
            let entry = lentry(f, larg_vals(args@, st1, w), st1);
            let c2 = run_cfg(fs, f.blocks@, 0, entry, (f2 - 1) as nat, w);
            !(c2 is UB) && (c2 matches CRes::Ret(sc, left) ==> ({
                let back = after_call(st1, sc.heap, sc.world, sc.room);
                match put(back, d, Some(larg_val(f.result, sc, w))) {
                    LRes::Ok(st2) => !(run_cfg(
                        fs,
                        bs,
                        next,
                        st2,
                        after_fuel(left, f2),
                        w,
                    ) is UB),
                    _ => false,
                }
            }))
        }),
    ensures
        ({
            let f = fs[k as int];
            let entry = lentry(f, larg_vals(args@, st1, w), st1);
            let whole = |g: nat|
                match run_cfg(fs, f.blocks@, 0, entry, (g - 1) as nat, w) {
                    CRes::Ret(sc, left) => {
                        let back = after_call(st1, sc.heap, sc.world, sc.room);
                        match put(back, d, Some(larg_val(f.result, sc, w))) {
                            LRes::Ok(st2) => run_cfg(
                                fs,
                                bs,
                                next,
                                st2,
                                after_fuel(left, g),
                                w,
                            ),
                            _ => CRes::UB,
                        }
                    },
                    r => r,
                };
            prefix(cres_events(whole(f1)), cres_events(whole(f2)))
        }),
    decreases f1, 0nat,
{
    let f = fs[k as int];
    let entry = lentry(f, larg_vals(args@, st1, w), st1);
    let (g1, g2) = ((f1 - 1) as nat, (f2 - 1) as nat);
    let (c1, c2) = (
        run_cfg(fs, f.blocks@, 0, entry, g1, w),
        run_cfg(fs, f.blocks@, 0, entry, g2, w),
    );
    // { the callee gets at least as far with more fuel }
    lemma_run_cfg_events_mono(fs, f.blocks@, 0, entry, g1, g2, w);
    if let CRes::Ret(sc, left) = c1 {
        // { it returned with g1: with g2 it returns the same way }
        lemma_run_cfg_mono(fs, f.blocks@, 0, entry, g1, g2, w);
        lemma_ret_left(fs, f.blocks@, 0, entry, g1, w);
        let back = after_call(st1, sc.heap, sc.world, sc.room);
        let r = Some(larg_val(f.result, sc, w));
        if let LRes::Ok(st2) = put(back, d, r) {
            let h2 = (left + (f2 - f1)) as nat;
            assert(after_fuel(left, f1) == left);
            assert(after_fuel(h2, f2) == h2);
            lemma_run_cfg_events_mono(fs, bs, next, st2, left, h2, w);
        }
    } else if let CRes::Ret(sc, left) = c2 {
        // { c1 stopped, with events that c2's state extends; and the rest
        //   of the run from c2 extends them too }
        let back = after_call(st1, sc.heap, sc.world, sc.room);
        let r = Some(larg_val(f.result, sc, w));
        lemma_put_world(back, d, r);
        if let LRes::Ok(st2) = put(back, d, r) {
            let h = after_fuel(left, f2);
            lemma_run_cfg_events(fs, bs, next, st2, h, w);
            let rest = run_cfg(fs, bs, next, st2, h, w);
            lemma_prefix_trans(
                cres_events(c1),
                sc.world.events,
                cres_events(rest),
            );
        }
    }
}

} // verus!
