// SPDX-License-Identifier: LicenseRef-MITNC-1.0

//! How a machine state of the LLVM model represents a state of the IR: each
//! block keeps its number in the heap, laid out by its type (`lay_out`), and
//! the two agree (`agree`) when the registers, heap and world match.

#[allow(unused_imports)] // used only in specifications and proofs
use crate::ir::*;
#[allow(unused_imports)] // used only in specifications and proofs
use crate::lir::*;
#[allow(unused_imports)] // used only in specifications and proofs
use crate::prog::*;
#[allow(unused_imports)] // used only in specifications and proofs
use crate::sem::*;
#[allow(unused_imports)] // used only in specifications and proofs
use crate::shape::*;
#[allow(unused_imports)] // used only in specifications and proofs
use crate::shape_sound::*;
use vstd::prelude::*;

verus! {

// ===== the layout of blocks =============================================

/// How a block of type `t` holding `o` is laid out in the heap.
pub open spec fn lay_out(c: Cert, t: Ty, o: Obj) -> Obj {
    match o {
        Obj::Words(ws) => match shape_of(c, t) {
            Some(Shape::Array(_)) => {
                Obj::Words(seq![Val::Int(ws.len() as int)] + ws)
            },
            _ => Obj::Words(ws),
        },
        Obj::Bytes(s) => Obj::Bytes(s),
    }
}

/// The heap `h` lays out the blocks of `m` that `ht` covers, and allocates
/// next where `m` does.  Each of these blocks fits in the address space.
pub open spec fn mem_rel(
    c: Cert,
    ht: HeapTys,
    m: Mem,
    h: Heap,
    w: Width,
) -> bool {
    &&& h.next == m.next
    &&& forall|b: Block|
        #[trigger] ht.dom().contains(b) ==> {
            &&& h.blocks.dom().contains(b)
            &&& h.blocks[b] == lay_out(c, ht[b], m.blocks[b])
            &&& words_len(h, b) * word_bytes(w) <= max_int(w)
        }
}

/// The word of a block of type `t` that holds word `i` of the IR's block:
/// the same one, or for an array the next one, after its length.
pub open spec fn lay_index(c: Cert, t: Ty, i: nat) -> nat {
    match shape_of(c, t) {
        Some(Shape::Array(_)) => i + 1,
        _ => i,
    }
}

/// Where place `l` of the IR's memory is in the heap.
pub open spec fn lay_loc(c: Cert, ht: HeapTys, l: Loc) -> Loc {
    Loc { block: l.block, index: lay_index(c, ht[l.block], l.index) }
}

/// Block `b` of `h` is an array of `len` elements: its length in word `0`,
/// the elements after it, and its size in bytes within `max_int(W)`.
pub open spec fn arr_at(h: Heap, b: Block, len: int, w: Width) -> bool {
    &&& 0 <= len
    &&& words_len(h, b) == len + 1
    &&& read_loc(h, Loc { block: b, index: 0 }) == Some(Val::Int(len))
    &&& (len + 1) * word_bytes(w) <= max_int(w)
}

/// The heap holds at `lay_loc(l)` what the IR's memory holds at `l`.
pub proof fn lemma_lay_read(
    c: Cert,
    ht: HeapTys,
    m: Mem,
    h: Heap,
    w: Width,
    l: Loc,
)
    requires
        mem_rel(c, ht, m, h, w),
        ht.dom().contains(l.block),
        read_loc(m, l) is Some,
    ensures
        read_loc(h, lay_loc(c, ht, l)) == read_loc(m, l),
        (lay_loc(c, ht, l).index as int) < words_len(h, l.block),
{
    let b = l.block;
    assert(h.blocks.dom().contains(b));
    if let Obj::Words(ws) = m.blocks[b] {
        if let Some(Shape::Array(_)) = shape_of(c, ht[b]) {
            // { the block is the length, then ws }
            let cs = seq![Val::Int(ws.len() as int)] + ws;
            assert(cs[l.index as int + 1] == ws[l.index as int]);
        }
    }
}

/// An array's block in the heap has its length first.
pub proof fn lemma_lay_len(
    c: Cert,
    ht: HeapTys,
    m: Mem,
    h: Heap,
    w: Width,
    b: Block,
)
    requires
        mem_rel(c, ht, m, h, w),
        ht.dom().contains(b),
        shape_of(c, ht[b]) matches Some(Shape::Array(_)),
        m.blocks.dom().contains(b),
        m.blocks[b] is Words,
    ensures
        arr_at(h, b, words_len(m, b), w),
{
    let ws = m.blocks[b]->Words_0;
    let cs = seq![Val::Int(ws.len() as int)] + ws;
    assert(h.blocks[b] == Obj::Words(cs));
    assert(cs[0] == Val::Int(ws.len() as int));
}

/// Writing `v` to place `l` and to its word in the heap keeps `mem_rel`.
pub proof fn lemma_lay_write(
    c: Cert,
    ht: HeapTys,
    m: Mem,
    h: Heap,
    w: Width,
    l: Loc,
    v: Val,
)
    requires
        mem_rel(c, ht, m, h, w),
        ht.dom().contains(l.block),
        read_loc(m, l) is Some,
    ensures
        mem_rel(
            c,
            ht,
            write_loc(m, l, v),
            write_loc(h, lay_loc(c, ht, l), v),
            w,
        ),
{
    let (b0, i) = (l.block, l.index as int);
    let (m2, h2) = (write_loc(m, l, v), write_loc(h, lay_loc(c, ht, l), v));
    lemma_lay_read(c, ht, m, h, w, l);
    let ws = m.blocks[b0]->Words_0;
    assert forall|b: Block| #[trigger] ht.dom().contains(b) implies {
        &&& h2.blocks.dom().contains(b)
        &&& h2.blocks[b] == lay_out(c, ht[b], m2.blocks[b])
        &&& words_len(h2, b) * word_bytes(w) <= max_int(w)
    } by {
        if b == b0 {
            if let Some(Shape::Array(_)) = shape_of(c, ht[b]) {
                // { the length stays, element i is word i + 1 }
                let n = Val::Int(ws.len() as int);
                assert(seq![n] + ws.update(i, v) =~= (seq![n] + ws).update(
                    i + 1,
                    v,
                ));
            }
        }
    }
}

/// A new block of type `t` holding `o` in the IR's memory, and the same
/// block laid out in the heap, keep `mem_rel` for `ht` extended with it.
pub proof fn lemma_rel_alloc(
    c: Cert,
    ht: HeapTys,
    m: Mem,
    h: Heap,
    w: Width,
    o: Obj,
    t: Ty,
)
    requires
        mem_rel(c, ht, m, h, w),
        !ht.dom().contains(m.next),
        words_len(alloc(h, lay_out(c, t, o)), m.next) * word_bytes(w)
            <= max_int(w),
    ensures
        mem_rel(
            c,
            ht.insert(m.next, t),
            alloc(m, o),
            alloc(h, lay_out(c, t, o)),
            w,
        ),
{
    let (ht2, m2) = (ht.insert(m.next, t), alloc(m, o));
    let h2 = alloc(h, lay_out(c, t, o));
    // { the new block is block m.next of both; the others are as they were }
    assert forall|b: Block| #[trigger] ht2.dom().contains(b) implies {
        &&& h2.blocks.dom().contains(b)
        &&& h2.blocks[b] == lay_out(c, ht2[b], m2.blocks[b])
        &&& words_len(h2, b) * word_bytes(w) <= max_int(w)
    } by {
        if b != m.next {
            assert(ht.dom().contains(b));
            assert(block(h2, b) == block(h, b));
        }
    }
}

// ===== the runtime ======================================================

/// A string, or `nil`, has the same characters in the heap as in the IR's
/// memory: its block is laid out as itself.
pub proof fn lemma_str_same(
    c: Cert,
    ht: HeapTys,
    m: Mem,
    h: Heap,
    w: Width,
    p: Ptr,
)
    requires
        mem_rel(c, ht, m, h, w),
        mem_has(c, ht, m),
        p is Null || val_has(ht, Val::Ptr(p), Ty::Str),
    ensures
        str_of(m, p) == str_of(h, p),
{
    if let Ptr::Ref(b) = p {
        // { b has type Str: it holds bytes, which the heap holds as they are }
        assert(ht.dom().contains(b));
        assert(m.blocks[b] is Bytes);
        assert(block(h, b) == block(m, b));
    }
}

/// The memory a call leaves in the heap `h`, where the IR's memory went
/// from `m` to `m2`: the same new block, if there is one.
pub open spec fn heap_after(m: Mem, m2: Mem, h: Heap) -> Heap {
    if m2.next > m.next {
        alloc(h, m2.blocks[m.next])
    } else {
        h
    }
}

/// A `Sys` or `Lib` function reads only the characters of the strings it
/// is given, and makes at most one new block, a string, at `next`.  So on a
/// heap `h` with the same strings and the same `next` as the IR's memory
/// `m`, it does what it does on `m`, and leaves the same new block.
pub proof fn lemma_lib_same(
    f: Rt,
    vs: Seq<Val>,
    m: Mem,
    h: Heap,
    wd: World,
    w: Width,
)
    requires
        !(f is Alloc),
        m.next == h.next,
        str_of(m, ptr_arg(vs, 0)) == str_of(h, ptr_arg(vs, 0)),
        str_of(m, ptr_arg(vs, 1)) == str_of(h, ptr_arg(vs, 1)),
    ensures
        rt_call(f, vs, m, wd, w) matches RtRes::Ret(r, m2, w2) ==> {
            &&& rt_call(f, vs, h, wd, w) == RtRes::Ret(
                r,
                heap_after(m, m2, h),
                w2,
            )
            &&& m2 == m || {
                &&& m2.blocks[m.next] is Bytes
                &&& m2 == alloc(m, m2.blocks[m.next])
            }
        },
        !(rt_call(f, vs, m, wd, w) is Ret) ==> rt_call(f, vs, h, wd, w)
            == rt_call(f, vs, m, wd, w),
{
    reveal(rt_call);
}

// ===== agreement ========================================================

/// Machine state `st` agrees with state `env` of the IR, for a function
/// whose temporaries are below `base` and whose pointer temporaries have
/// the types `g`, in a program of `lits` string literals.
pub open spec fn agree(
    c: Cert,
    lits: nat,
    g: Seq<Ty>,
    ht: HeapTys,
    env: Env,
    st: LState,
    base: Reg,
    w: Width,
) -> bool {
    &&& state_has(c, lits, ht, env, g)
    &&& forall|r: Reg|
        r < base ==> #[trigger] read_reg(st, r, w) == read_temp(env, r, w)
    &&& forall|r: Reg|
        r < base ==> #[trigger] read_preg(st, r) == read_ptr(env, r)
    &&& mem_rel(c, ht, env.mem, st.heap, w)
    &&& st.world == env.world
    &&& st.room <= max_int(w)
}

/// `st` agrees with `env` for a heap typing that extends `ht`.
pub open spec fn agree_grown(
    c: Cert,
    lits: nat,
    g: Seq<Ty>,
    ht: HeapTys,
    env: Env,
    st: LState,
    base: Reg,
    w: Width,
) -> bool {
    exists|ht2: HeapTys|
        grows(ht, ht2) && #[trigger] agree(c, lits, g, ht2, env, st, base, w)
}

/// Agreement with `ht` itself.
pub proof fn lemma_agree_grown(
    c: Cert,
    lits: nat,
    g: Seq<Ty>,
    ht: HeapTys,
    env: Env,
    st: LState,
    base: Reg,
    w: Width,
)
    requires
        agree(c, lits, g, ht, env, st, base, w),
    ensures
        agree_grown(c, lits, g, ht, env, st, base, w),
{
    assert(grows(ht, ht));
}

/// Code that keeps the registers below `base`, the heap and the world
/// keeps agreement.
pub proof fn lemma_agree_same(
    c: Cert,
    lits: nat,
    g: Seq<Ty>,
    ht: HeapTys,
    env: Env,
    st: LState,
    st2: LState,
    base: Reg,
    w: Width,
)
    requires
        agree(c, lits, g, ht, env, st, base, w),
        same_below(st, st2, base, w),
    ensures
        agree(c, lits, g, ht, env, st2, base, w),
{
    assert forall|r: Reg| r < base implies #[trigger] read_reg(st2, r, w)
        == read_temp(env, r, w) by {
        assert(read_reg(st, r, w) == read_reg(st2, r, w));
    }
    assert forall|r: Reg| r < base implies #[trigger] read_preg(st2, r)
        == read_ptr(env, r) by {
        assert(read_preg(st, r) == read_preg(st2, r));
    }
}

/// Writing the same integer to temporary `t` and register `t` keeps
/// agreement.
pub proof fn lemma_agree_set(
    c: Cert,
    lits: nat,
    g: Seq<Ty>,
    ht: HeapTys,
    env: Env,
    st: LState,
    t: Temp,
    v: int,
    base: Reg,
    w: Width,
)
    requires
        agree(c, lits, g, ht, env, st, base, w),
    ensures
        agree(c, lits, g, ht, set_temp(env, t, v), set_reg(st, t, v), base, w),
{
    reveal(set_temp);
    reveal(set_reg);
    let (env2, st2) = (set_temp(env, t, v), set_reg(st, t, v));
    // { an integer temporary: the pointers and memory are as they were }
    lemma_temps_same(ht, env, env2, g);
    assert forall|r: Reg| r < base implies #[trigger] read_reg(st2, r, w)
        == read_temp(env2, r, w) by {
        if r != t {
            assert(read_reg(st, r, w) == read_temp(env, r, w));
        }
    }
    assert forall|r: Reg| r < base implies #[trigger] read_preg(st2, r)
        == read_ptr(env2, r) by {
        assert(read_preg(st, r) == read_ptr(env, r));
    }
}

/// Writing the same pointer to pointer temporary `x` and pointer register
/// `x` keeps agreement, when the pointer has the temporary's type.
pub proof fn lemma_agree_set_ptr(
    c: Cert,
    lits: nat,
    g: Seq<Ty>,
    ht: HeapTys,
    env: Env,
    st: LState,
    x: Temp,
    p: Ptr,
    base: Reg,
    w: Width,
)
    requires
        agree(c, lits, g, ht, env, st, base, w),
        ptr_ty(g, x) matches Some(t) ==> val_has(ht, Val::Ptr(p), t),
    ensures
        agree(c, lits, g, ht, set_ptr(env, x, p), set_preg(st, x, p), base, w),
{
    reveal(set_preg);
    let (env2, st2) = (set_ptr(env, x, p), set_preg(st, x, p));
    // { x now holds p, of its type; the other temporaries are as they were }
    assert forall|y: Temp| #[trigger] temp_has(ht, env2, g, y) by {
        assert(temp_has(ht, env, g, y));
    }
    assert forall|r: Reg| r < base implies #[trigger] read_reg(st2, r, w)
        == read_temp(env2, r, w) by {
        assert(read_reg(st, r, w) == read_temp(env, r, w));
    }
    assert forall|r: Reg| r < base implies #[trigger] read_preg(st2, r)
        == read_ptr(env2, r) by {
        if r != x {
            assert(read_preg(st, r) == read_ptr(env, r));
        }
    }
}

/// A call that leaves the IR's memory `m2` and the heap `h2`, laid out
/// for `ht2`, and the world `wd` on both sides, keeps agreement, if the
/// IR's state is still well-typed: the temporaries and registers are as
/// they were.
pub proof fn lemma_agree_after(
    c: Cert,
    lits: nat,
    g: Seq<Ty>,
    ht: HeapTys,
    ht2: HeapTys,
    env: Env,
    st: LState,
    m2: Mem,
    h2: Heap,
    wd: World,
    room: nat,
    base: Reg,
    w: Width,
)
    requires
        agree(c, lits, g, ht, env, st, base, w),
        state_has(c, lits, ht2, after(env, m2, wd), g),
        mem_rel(c, ht2, m2, h2, w),
        room <= max_int(w),
    ensures
        agree(
            c,
            lits,
            g,
            ht2,
            after(env, m2, wd),
            after_call(st, h2, wd, room),
            base,
            w,
        ),
{
    let (env2, st2) = (after(env, m2, wd), after_call(st, h2, wd, room));
    assert forall|r: Reg| r < base implies #[trigger] read_reg(st2, r, w)
        == read_temp(env2, r, w) by {
        assert(read_reg(st, r, w) == read_temp(env, r, w));
    }
    assert forall|r: Reg| r < base implies #[trigger] read_preg(st2, r)
        == read_ptr(env2, r) by {
        assert(read_preg(st, r) == read_ptr(env, r));
    }
}

/// Writing a value of type `t` to a place of type `t` and to its word in
/// the heap keeps agreement.
pub proof fn lemma_agree_write(
    c: Cert,
    lits: nat,
    g: Seq<Ty>,
    ht: HeapTys,
    env: Env,
    st: LState,
    base: Reg,
    w: Width,
    l: Loc,
    v: Val,
    t: Ty,
)
    requires
        agree(c, lits, g, ht, env, st, base, w),
        ht.dom().contains(l.block),
        word_ty(c, ht[l.block], l.index) == Some(t),
        val_has(ht, v, t),
        read_loc(env.mem, l) is Some,
    ensures
        agree(
            c,
            lits,
            g,
            ht,
            with_mem(env, write_loc(env.mem, l, v)),
            with_heap(st, write_loc(st.heap, lay_loc(c, ht, l), v)),
            base,
            w,
        ),
{
    let env2 = with_mem(env, write_loc(env.mem, l, v));
    let st2 = with_heap(st, write_loc(st.heap, lay_loc(c, ht, l), v));
    // { the IR's memory stays well-typed, and laid out in the heap }
    lemma_write_has(c, ht, env.mem, l, v, t);
    lemma_temps_same(ht, env, env2, g);
    lemma_lay_write(c, ht, env.mem, st.heap, w, l, v);
    // { the registers and temporaries are as they were }
    assert forall|r: Reg| r < base implies #[trigger] read_reg(st2, r, w)
        == read_temp(env2, r, w) by {
        assert(read_reg(st, r, w) == read_temp(env, r, w));
    }
    assert forall|r: Reg| r < base implies #[trigger] read_preg(st2, r)
        == read_ptr(env2, r) by {
        assert(read_preg(st, r) == read_ptr(env, r));
    }
}

// ===== where a program starts ===========================================

/// A program starts in states that agree, whatever the scratch base, for a
/// cap on the runtime below `2^(W-1)` bytes: no temporary or register is
/// set, and the string literals are the same blocks of bytes.
pub proof fn lemma_init_agree(
    p: Prog,
    c: Cert,
    input: Seq<u8>,
    cap: nat,
    base: Reg,
    w: Width,
)
    requires
        cap <= max_int(w),
    ensures
        agree(
            c,
            p.strs@.len(),
            c.main@,
            init_tys(p.strs@.len()),
            init_env(p, input),
            init_state(p.strs@, input, cap),
            base,
            w,
        ),
{
    let n = p.strs@.len();
    let ht = init_tys(n);
    let env = init_env(p, input);
    let h = init_state(p.strs@, input, cap).heap;
    lemma_init_has(p, c, input);
    vstd::set_lib::range_set_properties(0, n);
    // { literal b is block b of bytes, of type Str: laid out as it is }
    assert forall|b: Block| #[trigger] ht.dom().contains(b) implies {
        &&& h.blocks.dom().contains(b)
        &&& h.blocks[b] == lay_out(c, ht[b], env.mem.blocks[b])
        &&& words_len(h, b) * word_bytes(w) <= max_int(w)
    } by {}
}

} // verus!
