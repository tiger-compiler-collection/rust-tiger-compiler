// SPDX-License-Identifier: LicenseRef-MITNC-1.0

//! What a well-typed program guarantees of its runs: in a well-typed state
//! each access fits its block, and a run keeps the state well-typed
//! (`theorem_shapes_sound`).

#[allow(unused_imports)] // used only in specifications and proofs
use crate::ir::*;
#[allow(unused_imports)] // used only in specifications and proofs
use crate::prog::*;
#[allow(unused_imports)] // used only in specifications and proofs
use crate::sem::*;
#[allow(unused_imports)] // used only in specifications and proofs
use crate::shape::*;
use vstd::prelude::*;

verus! {

// ===== well-typed states =================================================

/// The types of the blocks a heap typing covers.
pub type HeapTys = Map<Block, Ty>;

/// Value `v` has type `t`.  Here `nil` has every pointer type, not only the
/// record types as in `shape.rs`, because a pointer temporary that was
/// never assigned reads as `nil`.  The runtime reads a `nil` string as the
/// empty string.
pub open spec fn val_has(ht: HeapTys, v: Val, t: Ty) -> bool {
    match v {
        Val::Int(_) => t == Ty::Int,
        Val::Ptr(Ptr::Null) => is_ptr(t),
        Val::Ptr(Ptr::Ref(b)) => {
            is_ptr(t) && ht.dom().contains(b) && ht[b] == t
        },
    }
}

/// The values `vs` have the types `ts`, one each.
pub open spec fn vals_have(ht: HeapTys, vs: Seq<Val>, ts: Seq<Ty>) -> bool {
    &&& vs.len() == ts.len()
    &&& forall|k: int|
        0 <= k < vs.len() ==> #[trigger] val_has(ht, vs[k], ts[k])
}

/// The type of word `i` of a block of type `t`.
pub open spec fn word_ty(c: Cert, t: Ty, i: nat) -> Option<Ty> {
    match shape_of(c, t) {
        Some(Shape::Record(fs)) => if i < fs@.len() {
            Some(fs@[i as int])
        } else {
            None
        },
        Some(Shape::Array(e)) => Some(e),
        None => None,
    }
}

/// A block of type `t` can hold `o`.
pub open spec fn obj_has(c: Cert, ht: HeapTys, o: Obj, t: Ty) -> bool {
    match o {
        Obj::Bytes(_) => t == Ty::Str,
        Obj::Words(ws) => match shape_of(c, t) {
            Some(Shape::Record(fs)) => vals_have(ht, ws, fs@),
            Some(Shape::Array(e)) => {
                forall|k: int|
                    0 <= k < ws.len() ==> #[trigger] val_has(ht, ws[k], e)
            },
            None => false,
        },
    }
}

/// Memory `m` agrees with `ht`: every block it covers was allocated and
/// can hold what it holds.
pub open spec fn mem_has(c: Cert, ht: HeapTys, m: Mem) -> bool {
    forall|b: Block|
        #[trigger] ht.dom().contains(b) ==> {
            &&& b < m.next
            &&& m.blocks.dom().contains(b)
            &&& obj_has(c, ht, m.blocks[b], ht[b])
        }
}

/// The `n` string literals are blocks of type `Str`.
pub open spec fn lits_have(ht: HeapTys, n: nat) -> bool {
    forall|k: Block|
        #![trigger ht.dom().contains(k)]
        k < n ==> ht.dom().contains(k) && ht[k] == Ty::Str
}

/// Pointer temporary `x` holds a value of its type, if it has one.
pub open spec fn temp_has(ht: HeapTys, env: Env, g: Seq<Ty>, x: Temp) -> bool {
    match ptr_ty(g, x) {
        Some(t) => val_has(ht, Val::Ptr(read_ptr(env, x)), t),
        None => true,
    }
}

/// Every pointer temporary of a pointer type holds a value of its type.
pub open spec fn temps_have(ht: HeapTys, env: Env, g: Seq<Ty>) -> bool {
    forall|x: Temp| #[trigger] temp_has(ht, env, g, x)
}

/// State `env` of a function whose pointer temporaries have the types `g`,
/// in a program of `n` string literals, agrees with `ht`.
pub open spec fn state_has(
    c: Cert,
    n: nat,
    ht: HeapTys,
    env: Env,
    g: Seq<Ty>,
) -> bool {
    &&& mem_has(c, ht, env.mem)
    &&& lits_have(ht, n)
    &&& temps_have(ht, env, g)
}

/// `ht2` extends `ht`: every block keeps its type.
pub open spec fn grows(ht: HeapTys, ht2: HeapTys) -> bool {
    forall|b: Block|
        #[trigger] ht.dom().contains(b) ==> ht2.dom().contains(b) && ht2[b]
            == ht[b]
}

/// The functions `fs` have the types `c` gives them.
pub open spec fn funs_have(fs: Seq<Fun>, c: Cert, n: nat) -> bool {
    &&& fs.len() == c.funs@.len()
    &&& forall|k: int|
        0 <= k < fs.len() ==> #[trigger] fun_ok(fs[k], c.funs@[k], c, n)
}

// ===== extending the heap typing =========================================

pub proof fn lemma_grows_trans(a: HeapTys, b: HeapTys, d: HeapTys)
    requires
        grows(a, b),
        grows(b, d),
    ensures
        grows(a, d),
{
}

/// A value keeps its type when the heap typing grows.
pub proof fn lemma_val_grows(ht: HeapTys, ht2: HeapTys, v: Val, t: Ty)
    requires
        val_has(ht, v, t),
        grows(ht, ht2),
    ensures
        val_has(ht2, v, t),
{
}

proof fn lemma_vals_grows(ht: HeapTys, ht2: HeapTys, vs: Seq<Val>, ts: Seq<Ty>)
    requires
        vals_have(ht, vs, ts),
        grows(ht, ht2),
    ensures
        vals_have(ht2, vs, ts),
{
    assert forall|k: int| 0 <= k < vs.len() implies #[trigger] val_has(
        ht2,
        vs[k],
        ts[k],
    ) by {
        lemma_val_grows(ht, ht2, vs[k], ts[k]);
    }
}

proof fn lemma_obj_grows(c: Cert, ht: HeapTys, ht2: HeapTys, o: Obj, t: Ty)
    requires
        obj_has(c, ht, o, t),
        grows(ht, ht2),
    ensures
        obj_has(c, ht2, o, t),
{
    if let Obj::Words(ws) = o {
        match shape_of(c, t) {
            Some(Shape::Record(fs)) => lemma_vals_grows(ht, ht2, ws, fs@),
            Some(Shape::Array(e)) => {
                assert forall|k: int|
                    0 <= k < ws.len() implies #[trigger] val_has(
                    ht2,
                    ws[k],
                    e,
                ) by {
                    lemma_val_grows(ht, ht2, ws[k], e);
                }
            },
            None => {},
        }
    }
}

pub proof fn lemma_temps_grows(ht: HeapTys, ht2: HeapTys, env: Env, g: Seq<Ty>)
    requires
        temps_have(ht, env, g),
        grows(ht, ht2),
    ensures
        temps_have(ht2, env, g),
{
    assert forall|x: Temp| #[trigger] temp_has(ht2, env, g, x) by {
        assert(temp_has(ht, env, g, x));
        if let Some(t) = ptr_ty(g, x) {
            lemma_val_grows(ht, ht2, Val::Ptr(read_ptr(env, x)), t);
        }
    }
}

proof fn lemma_lits_grows(ht: HeapTys, ht2: HeapTys, n: nat)
    requires
        lits_have(ht, n),
        grows(ht, ht2),
    ensures
        lits_have(ht2, n),
{
    assert forall|k: Block|
        #![trigger ht2.dom().contains(k)]
        k < n implies ht2.dom().contains(k) && ht2[k] == Ty::Str by {
        assert(ht.dom().contains(k));
    }
}

/// The same pointer temporaries, the same types.
pub proof fn lemma_temps_same(ht: HeapTys, env: Env, env2: Env, g: Seq<Ty>)
    requires
        temps_have(ht, env, g),
        env2.ptrs == env.ptrs,
    ensures
        temps_have(ht, env2, g),
{
    assert forall|x: Temp| #[trigger] temp_has(ht, env2, g, x) by {
        assert(temp_has(ht, env, g, x));
    }
}

// ===== changing memory ===================================================

/// A new block of type `t` holding `o`: `ht` extended with it agrees with
/// the new memory.
pub proof fn lemma_alloc_has(c: Cert, ht: HeapTys, m: Mem, o: Obj, t: Ty)
    requires
        mem_has(c, ht, m),
        obj_has(c, ht, o, t),
    ensures
        grows(ht, ht.insert(m.next, t)),
        mem_has(c, ht.insert(m.next, t), alloc(m, o)),
{
    let ht2 = ht.insert(m.next, t);
    let m2 = alloc(m, o);
    // { m.next has no type yet: every block with one is below it }
    assert(!ht.dom().contains(m.next));
    assert(grows(ht, ht2));
    assert forall|b: Block| #[trigger] ht2.dom().contains(b) implies {
        &&& b < m2.next
        &&& m2.blocks.dom().contains(b)
        &&& obj_has(c, ht2, m2.blocks[b], ht2[b])
    } by {
        if b == m.next {
            lemma_obj_grows(c, ht, ht2, o, t);
        } else {
            lemma_obj_grows(c, ht, ht2, m.blocks[b], ht[b]);
        }
    }
}

/// Writing a value of type `t` to a word of type `t` keeps memory in
/// agreement with `ht`.
pub proof fn lemma_write_has(
    c: Cert,
    ht: HeapTys,
    m: Mem,
    l: Loc,
    v: Val,
    t: Ty,
)
    requires
        mem_has(c, ht, m),
        ht.dom().contains(l.block),
        word_ty(c, ht[l.block], l.index) == Some(t),
        val_has(ht, v, t),
    ensures
        mem_has(c, ht, write_loc(m, l, v)),
{
    let m2 = write_loc(m, l, v);
    let b0 = l.block;
    let i = l.index as int;
    assert forall|b: Block| #[trigger] ht.dom().contains(b) implies {
        &&& b < m2.next
        &&& m2.blocks.dom().contains(b)
        &&& obj_has(c, ht, m2.blocks[b], ht[b])
    } by {
        if b == b0 {
            if let Obj::Words(ws) = m.blocks[b0] {
                if i < ws.len() {
                    let ws2 = ws.update(i, v);
                    // { the block now holds ws2: word i is v }
                    assert(m2.blocks[b0] == Obj::Words(ws2));
                    match shape_of(c, ht[b0]) {
                        Some(Shape::Record(fs)) => {
                            assert forall|k: int|
                                0 <= k < ws2.len() implies #[trigger] val_has(
                                ht,
                                ws2[k],
                                fs@[k],
                            ) by {
                                if k != i {
                                    assert(val_has(ht, ws[k], fs@[k]));
                                }
                            }
                        },
                        Some(Shape::Array(e)) => {
                            assert forall|k: int|
                                0 <= k < ws2.len() implies #[trigger] val_has(
                                ht,
                                ws2[k],
                                e,
                            ) by {
                                if k != i {
                                    assert(val_has(ht, ws[k], e));
                                }
                            }
                        },
                        None => {},
                    }
                }
            }
        }
    }
}

// ===== expressions =======================================================

/// The pointer of an address.
pub open spec fn addr_ptr(a: Addr) -> PExp {
    match a {
        Addr::Field(p, _) => p,
        Addr::Elem(p, _) => p,
    }
}

/// Place `l` holds a value of type `t`.
pub open spec fn word_has(ht: HeapTys, m: Mem, l: Loc, t: Ty) -> bool {
    match read_loc(m, l) {
        Some(v) => val_has(ht, v, t),
        None => false,
    }
}

/// A pointer expression of type `t` evaluates to a pointer of type `t`, or
/// faults.
pub proof fn lemma_pty_has(
    p: PExp,
    t: Ty,
    c: Cert,
    n: nat,
    g: Seq<Ty>,
    ht: HeapTys,
    env: Env,
    mode: Mode,
)
    requires
        pty(p, c, n, g) == Some(t),
        state_has(c, n, ht, env, g),
    ensures
        peval(p, env, mode) matches PEv::Val(x) ==> val_has(
            ht,
            Val::Ptr(x),
            t,
        ),
    decreases p,
{
    match p {
        PExp::Load(a) => lemma_addr_has(*a, t, c, n, g, ht, env, mode),
        PExp::Temp(x) => assert(temp_has(ht, env, g, x)),
        PExp::Str(k) => {
            // { literal k is block k, of type Str }
            assert(ht.dom().contains(k as nat));
        },
        _ => {},
    }
}

/// An address of type `t` finds, unless it faults, a word of type `t` in a
/// block of the type of its pointer: a field of a record type, or an
/// element of an array type.
pub proof fn lemma_addr_has(
    a: Addr,
    t: Ty,
    c: Cert,
    n: nat,
    g: Seq<Ty>,
    ht: HeapTys,
    env: Env,
    mode: Mode,
)
    requires
        addr_ty(a, c, n, g) == Some(t),
        state_has(c, n, ht, env, g),
    ensures
        eval_addr(a, env, mode) matches LEv::Loc(l) ==> {
            &&& ht.dom().contains(l.block)
            &&& pty(addr_ptr(a), c, n, g) == Some(ht[l.block])
            &&& word_ty(c, ht[l.block], l.index) == Some(t)
            &&& word_has(ht, env.mem, l, t)
        },
    decreases a,
{
    let p = addr_ptr(a);
    let tp = pty(p, c, n, g)->Some_0;
    lemma_pty_has(p, tp, c, n, g, ht, env, mode);
    if let LEv::Loc(l) = eval_addr(a, env, mode) {
        // { the pointer is block l.block, of type tp }
        let b = l.block;
        assert(peval(p, env, mode) == PEv::Val(Ptr::Ref(b)));
        assert(ht.dom().contains(b));
        if let Obj::Words(ws) = env.mem.blocks[b] {
            match a {
                Addr::Field(_, k) => {
                    // { a record of tp: field k is word k }
                    let fs = shape_of(c, tp)->Some_0->Record_0;
                    assert(val_has(ht, ws[k as int], fs@[k as int]));
                },
                Addr::Elem(_, _) => {
                    // { an array of tp: the index is inside it }
                    let e = shape_of(c, tp)->Some_0->Array_0;
                    assert(val_has(ht, ws[l.index as int], e));
                },
            }
        }
    }
}

/// An expression of type `t`, `nil` included, evaluates to a pointer of
/// type `t`, or faults.
pub proof fn lemma_p_has(
    p: PExp,
    t: Ty,
    c: Cert,
    n: nat,
    g: Seq<Ty>,
    ht: HeapTys,
    env: Env,
    mode: Mode,
)
    requires
        p_has(p, t, c, n, g),
        state_has(c, n, ht, env, g),
    ensures
        peval(p, env, mode) matches PEv::Val(x) ==> val_has(
            ht,
            Val::Ptr(x),
            t,
        ),
{
    if p != PExp::Nil {
        lemma_pty_has(p, t, c, n, g, ht, env, mode);
    }
}

pub proof fn lemma_arg_has(
    a: Arg,
    t: Ty,
    c: Cert,
    n: nat,
    g: Seq<Ty>,
    ht: HeapTys,
    env: Env,
    mode: Mode,
)
    requires
        arg_has(a, t, c, n, g),
        state_has(c, n, ht, env, g),
    ensures
        eval_arg(a, env, mode) matches VEv::Val(v) ==> val_has(ht, v, t),
{
    if let Arg::Ptr(p) = a {
        lemma_p_has(p, t, c, n, g, ht, env, mode);
    }
}

/// Arguments of the types `ts` evaluate to values of those types, or
/// fault.
pub proof fn lemma_args_has(
    a: Args,
    ts: Seq<Ty>,
    c: Cert,
    n: nat,
    g: Seq<Ty>,
    ht: HeapTys,
    env: Env,
    mode: Mode,
)
    requires
        args_have(a, ts, c, n, g),
        state_has(c, n, ht, env, g),
    ensures
        eval_args(a, env, mode) matches Evs::Vals(vs) ==> vals_have(
            ht,
            vs,
            ts,
        ),
    decreases a,
{
    reveal(eval_args);
    if let Args::Cons(x, r) = a {
        lemma_arg_has(x, ts[0], c, n, g, ht, env, mode);
        lemma_args_has(*r, ts.drop_first(), c, n, g, ht, env, mode);
        if let Evs::Vals(vs) = eval_args(a, env, mode) {
            let rest = eval_args(*r, env, mode)->Vals_0;
            let v = eval_arg(x, env, mode)->Val_0;
            assert(vs == seq![v] + rest);
            assert forall|k: int| 0 <= k < vs.len() implies #[trigger] val_has(
                ht,
                vs[k],
                ts[k],
            ) by {
                if k > 0 {
                    // { the rest of the values have the rest of the types }
                    assert(vs[k] == rest[k - 1]);
                    assert(ts[k] == ts.drop_first()[k - 1]);
                }
            }
        }
    }
}

/// A string is `nil` or a block of bytes: what the runtime is given.
pub proof fn lemma_str_has(c: Cert, ht: HeapTys, m: Mem, x: Ptr)
    requires
        mem_has(c, ht, m),
        val_has(ht, Val::Ptr(x), Ty::Str),
    ensures
        x matches Ptr::Ref(b) ==> block(m, b) matches Some(Obj::Bytes(_)),
{
}

// ===== statements ========================================================

/// Assigning a value of type `t` to a temporary that takes `t` keeps the
/// temporaries typed.
proof fn lemma_give_has(
    env: Env,
    d: Option<Dst>,
    v: Val,
    t: Ty,
    g: Seq<Ty>,
    ht: HeapTys,
)
    requires
        temps_have(ht, env, g),
        val_has(ht, v, t),
        d matches Some(x) ==> dst_ty(x, g) == Some(t),
    ensures
        temps_have(ht, give(env, d, Some(v)), g),
        give(env, d, Some(v)).mem == env.mem,
{
    lemma_give(env, d, Some(v));
    let env2 = give(env, d, Some(v));
    match d {
        Some(Dst::Int(i)) => {
            lemma_set_temp_frame(env, i, as_int(Some(v)));
            lemma_temps_same(ht, env, env2, g);
        },
        Some(Dst::Ptr(y)) => {
            // { y now holds v, of its type; the others are as they were }
            assert forall|x: Temp| #[trigger] temp_has(ht, env2, g, x) by {
                assert(temp_has(ht, env, g, x));
            }
        },
        None => {},
    }
}

/// Binding parameters of the types `ts` to values of those types keeps the
/// temporaries typed.
proof fn lemma_bind_has(
    ps: Seq<Dst>,
    vs: Seq<Val>,
    ts: Seq<Ty>,
    env: Env,
    g: Seq<Ty>,
    ht: HeapTys,
)
    requires
        temps_have(ht, env, g),
        vals_have(ht, vs, ts),
        ps.len() == ts.len(),
        forall|i: int|
            0 <= i < ps.len() ==> #[trigger] dst_ty(ps[i], g) == Some(ts[i]),
    ensures
        temps_have(ht, bind(ps, vs, env), g),
        bind(ps, vs, env).mem == env.mem,
    decreases ps.len(),
{
    if ps.len() > 0 && vs.len() > 0 {
        assert(dst_ty(ps[0], g) == Some(ts[0]));
        assert(val_has(ht, vs[0], ts[0]));
        lemma_give_has(env, Some(ps[0]), vs[0], ts[0], g, ht);
        let env1 = assign(env, ps[0], vs[0]);
        let (ps1, vs1) = (ps.drop_first(), vs.drop_first());
        let ts1 = ts.drop_first();
        // { the rest of the parameters, values and types }
        assert forall|i: int| 0 <= i < ps1.len() implies #[trigger] dst_ty(
            ps1[i],
            g,
        ) == Some(ts1[i]) by {
            assert(dst_ty(ps[i + 1], g) == Some(ts[i + 1]));
        }
        assert forall|k: int| 0 <= k < vs1.len() implies #[trigger] val_has(
            ht,
            vs1[k],
            ts1[k],
        ) by {
            assert(val_has(ht, vs[k + 1], ts[k + 1]));
        }
        lemma_bind_has(ps1, vs1, ts1, env1, g, ht);
    }
}

/// A call of a function with the types `ft`, on values of its parameters'
/// types, starts in a state of its body's types.
pub proof fn lemma_entry_has(
    fun: Fun,
    ft: FunTys,
    vs: Seq<Val>,
    env: Env,
    c: Cert,
    n: nat,
    ht: HeapTys,
)
    requires
        fun_ok(fun, ft, c, n),
        vals_have(ht, vs, ft.params@),
        mem_has(c, ht, env.mem),
        lits_have(ht, n),
    ensures
        state_has(c, n, ht, entry(fun, vs, env), ft.ptrs@),
{
    let g = ft.ptrs@;
    let env0 = start(env);
    // { no pointer temporary is set yet: each reads nil }
    assert forall|x: Temp| #[trigger] temp_has(ht, env0, g, x) by {}
    lemma_bind_has(fun.params@, vs, ft.params@, env0, g, ht);
}

/// A call returns, if it does, to a state of the caller's types.
proof fn lemma_returned_has(
    fun: Fun,
    ft: FunTys,
    env: Env,
    d: Option<Dst>,
    env1: Env,
    mode: Mode,
    c: Cert,
    n: nat,
    g: Seq<Ty>,
    ht: HeapTys,
    ht1: HeapTys,
)
    requires
        arg_has(fun.result, ft.result, c, n, ft.ptrs@),
        state_has(c, n, ht1, env1, ft.ptrs@),
        temps_have(ht, env, g),
        grows(ht, ht1),
        d matches Some(x) ==> dst_ty(x, g) == Some(ft.result),
    ensures
        returned(fun, env, d, env1, mode) matches Outcome::Done(env2)
            ==> state_has(c, n, ht1, env2, g),
{
    lemma_arg_has(fun.result, ft.result, c, n, ft.ptrs@, ht1, env1, mode);
    if let VEv::Val(v) = eval_arg(fun.result, env1, mode) {
        // { the caller's temporaries, with the callee's memory }
        let back = after(env, env1.mem, env1.world);
        lemma_temps_grows(ht, ht1, env, g);
        lemma_temps_same(ht1, env, back, g);
        lemma_give_has(back, d, v, ft.result, g, ht1);
    }
}

/// What a `Sys` or `Lib` function returns: nothing, an integer, or a new
/// string, as `rt_res_ty` says.
proof fn lemma_lib_ret(f: Rt, vs: Seq<Val>, m: Mem, w: World, width: Width)
    requires
        !(f is Alloc),
    ensures
        rt_call(f, vs, m, w, width) matches RtRes::Ret(r, m2, _) ==> {
            match rt_res_ty(f) {
                None => r == None::<Val> && m2 == m,
                Some(Ty::Int) => (r matches Some(Val::Int(_))) && m2 == m,
                Some(_) => {
                    &&& m2.blocks[m.next] is Bytes
                    &&& m2 == alloc(m, m2.blocks[m.next])
                    &&& r == Some(Val::Ptr(Ptr::Ref(m.next)))
                },
            }
        },
{
    reveal(rt_call);
}

/// The heap typing after a `Sys` or `Lib` call that took memory from `m`
/// to `m2`: its new block, if any, is a string.
pub open spec fn str_tys_after(ht: HeapTys, m: Mem, m2: Mem) -> HeapTys {
    if m2.next > m.next {
        ht.insert(m.next, Ty::Str)
    } else {
        ht
    }
}

/// A `Sys` or `Lib` call keeps the state typed; a new string has type
/// `Str`.  When it returns, the state before its result is assigned is
/// typed too, for the heap typing `str_tys_after` gives, and the result has
/// the function's result type.
pub proof fn lemma_lib_has(
    f: Rt,
    d: Option<Dst>,
    vs: Seq<Val>,
    env: Env,
    mode: Mode,
    c: Cert,
    n: nat,
    g: Seq<Ty>,
    ht: HeapTys,
) -> (ht2: HeapTys)
    requires
        !(f is Alloc),
        dst_has(d, rt_res_ty(f), g),
        state_has(c, n, ht, env, g),
    ensures
        grows(ht, ht2),
        rt_exec(f, d, vs, env, mode.width) matches Outcome::Done(env2)
            ==> state_has(c, n, ht2, env2, g),
        rt_call(f, vs, env.mem, env.world, mode.width) matches RtRes::Ret(
            r,
            m2,
            w2,
        ) ==> {
            &&& ht2 == str_tys_after(ht, env.mem, m2)
            &&& state_has(c, n, ht2, after(env, m2, w2), g)
            &&& rt_res_ty(f) matches Some(t) ==> r matches Some(v) && val_has(
                ht2,
                v,
                t,
            )
        },
{
    let m = env.mem;
    lemma_lib_ret(f, vs, m, env.world, mode.width);
    if let RtRes::Ret(r, m2, w2) = rt_call(f, vs, m, env.world, mode.width) {
        let back = after(env, m2, w2);
        lemma_temps_same(ht, env, back, g);
        match rt_res_ty(f) {
            None => ht,
            Some(Ty::Int) => {
                lemma_give_has(back, d, r->Some_0, Ty::Int, g, ht);
                ht
            },
            Some(_) => {
                // { a new block of bytes, of type Str }
                let ht2 = ht.insert(m.next, Ty::Str);
                lemma_alloc_has(c, ht, m, m2.blocks[m.next], Ty::Str);
                lemma_lits_grows(ht, ht2, n);
                lemma_temps_grows(ht, ht2, back, g);
                lemma_give_has(back, d, r->Some_0, Ty::Str, g, ht2);
                ht2
            },
        }
    } else {
        ht
    }
}

/// The block an `Alloc` function makes from the values `vs`.
pub open spec fn alloc_obj(k: Alloc, vs: Seq<Val>) -> Obj {
    let n = int_arg(vs, 0);
    match k {
        Alloc::Record => Obj::Words(vs),
        Alloc::Array => Obj::Words(copies(n, Val::Int(int_arg(vs, 1)))),
        Alloc::ArrayPtr => Obj::Words(copies(n, Val::Ptr(ptr_arg(vs, 1)))),
    }
}

/// The type of the block an `Alloc` call to `d` makes: that of the pointer
/// temporary it is assigned to.
pub open spec fn alloc_ty(d: Option<Dst>, g: Seq<Ty>) -> Ty {
    ptr_ty(g, d->Some_0->Ptr_0)->Some_0
}

/// An `Alloc` call keeps the state typed; the new block has the type of
/// the temporary it is assigned to.  When it returns, it has made the block
/// `alloc_obj` gives at `next`, the heap typing gives it that type, and the
/// state before its result is assigned is typed too.
pub proof fn lemma_alloc_call_has(
    k: Alloc,
    d: Option<Dst>,
    a: Args,
    vs: Seq<Val>,
    env: Env,
    mode: Mode,
    c: Cert,
    n: nat,
    g: Seq<Ty>,
    ht: HeapTys,
) -> (ht2: HeapTys)
    requires
        rt_ok(Rt::Alloc(k), d, a, c, n, g),
        state_has(c, n, ht, env, g),
        eval_args(a, env, mode) == Evs::Vals(vs),
    ensures
        grows(ht, ht2),
        rt_exec(Rt::Alloc(k), d, vs, env, mode.width) matches Outcome::Done(
            env2,
        ) ==> state_has(c, n, ht2, env2, g),
        ht2 == ht.insert(env.mem.next, alloc_ty(d, g)),
        !ht.dom().contains(env.mem.next),
        rt_call(
            Rt::Alloc(k),
            vs,
            env.mem,
            env.world,
            mode.width,
        ) matches RtRes::Ret(r, m2, w2) ==> {
            &&& m2 == alloc(env.mem, alloc_obj(k, vs))
            &&& w2 == env.world
            &&& r == Some(Val::Ptr(Ptr::Ref(env.mem.next)))
            &&& state_has(c, n, ht2, after(env, m2, w2), g)
        },
{
    reveal(rt_call);
    let m = env.mem;
    let t = ptr_ty(g, d->Some_0->Ptr_0)->Some_0;
    let o = alloc_obj(k, vs);
    // { the block can hold the values: they have the types of its words }
    match shape_of(c, t)->Some_0 {
        Shape::Record(fs) => {
            lemma_args_has(a, fs@, c, n, g, ht, env, mode);
        },
        Shape::Array(e) => {
            lemma_args_has(a, seq![Ty::Int, e], c, n, g, ht, env, mode);
            let v = match k {
                Alloc::ArrayPtr => Val::Ptr(ptr_arg(vs, 1)),
                _ => Val::Int(int_arg(vs, 1)),
            };
            assert(val_has(ht, vs[1], e));
            assert(val_has(ht, v, e));
            let ws = copies(int_arg(vs, 0), v);
            assert forall|i: int| 0 <= i < ws.len() implies #[trigger] val_has(
                ht,
                ws[i],
                e,
            ) by {}
        },
    }
    assert(obj_has(c, ht, o, t));
    let ht2 = ht.insert(m.next, t);
    lemma_alloc_has(c, ht, m, o, t);
    lemma_lits_grows(ht, ht2, n);
    if let RtRes::Ret(r, m2, w2) = rt_call(
        Rt::Alloc(k),
        vs,
        m,
        env.world,
        mode.width,
    ) {
        // { a pointer to the new block, of type t }
        let back = after(env, m2, w2);
        lemma_temps_grows(ht, ht2, env, g);
        lemma_temps_same(ht2, env, back, g);
        lemma_give_has(back, d, r->Some_0, t, g, ht2);
    }
    ht2
}

/// A runtime call keeps the state typed.
proof fn lemma_rt_has(
    f: Rt,
    d: Option<Dst>,
    a: Args,
    vs: Seq<Val>,
    env: Env,
    mode: Mode,
    c: Cert,
    n: nat,
    g: Seq<Ty>,
    ht: HeapTys,
) -> (ht2: HeapTys)
    requires
        rt_ok(f, d, a, c, n, g),
        state_has(c, n, ht, env, g),
        eval_args(a, env, mode) == Evs::Vals(vs),
    ensures
        grows(ht, ht2),
        rt_exec(f, d, vs, env, mode.width) matches Outcome::Done(env2)
            ==> state_has(c, n, ht2, env2, g),
{
    match f {
        Rt::Alloc(k) => {
            lemma_alloc_call_has(k, d, a, vs, env, mode, c, n, g, ht)
        },
        _ => lemma_lib_has(f, d, vs, env, mode, c, n, g, ht),
    }
}

/// A run of `s` from `env` that ends normally or by a `break` ends in a
/// state that agrees with `ht2`.
pub open spec fn ends_has(
    s: Stm,
    env: Env,
    fuel: nat,
    mode: Mode,
    fs: Seq<Fun>,
    c: Cert,
    n: nat,
    g: Seq<Ty>,
    ht2: HeapTys,
) -> bool {
    end_env(exec(s, env, fuel, mode, fs)) matches Some(env2) ==> state_has(
        c,
        n,
        ht2,
        env2,
        g,
    )
}

/// A well-typed statement run from a well-typed state ends, if it ends
/// normally or by a `break`, in a well-typed state, for a heap typing that
/// extends the first.  Each form of statement has a lemma of its own.
pub proof fn lemma_exec_has(
    s: Stm,
    env: Env,
    fuel: nat,
    mode: Mode,
    fs: Seq<Fun>,
    c: Cert,
    n: nat,
    g: Seq<Ty>,
    ht: HeapTys,
) -> (ht2: HeapTys)
    requires
        stm_ok(s, c, n, g),
        funs_have(fs, c, n),
        state_has(c, n, ht, env, g),
    ensures
        grows(ht, ht2),
        ends_has(s, env, fuel, mode, fs, c, n, g, ht2),
    decreases fuel, s, 1nat,
{
    match s {
        Stm::Move(..) => lemma_move_has(s, env, fuel, mode, fs, c, n, g, ht),
        Stm::PMove(..) => lemma_pmove_has(s, env, fuel, mode, fs, c, n, g, ht),
        Stm::Store(..) => lemma_store_has(s, env, fuel, mode, fs, c, n, g, ht),
        Stm::Seq(..) => lemma_seq_has(s, env, fuel, mode, fs, c, n, g, ht),
        Stm::If(..) => lemma_if_has(s, env, fuel, mode, fs, c, n, g, ht),
        Stm::While(..) => lemma_while_has(s, env, fuel, mode, fs, c, n, g, ht),
        Stm::Call(..) => lemma_call_has(s, env, fuel, mode, fs, c, n, g, ht),
        Stm::RtCall(..) => {
            lemma_rtcall_has(s, env, fuel, mode, fs, c, n, g, ht)
        },
        _ => ht,
    }
}

proof fn lemma_move_has(
    s: Stm,
    env: Env,
    fuel: nat,
    mode: Mode,
    fs: Seq<Fun>,
    c: Cert,
    n: nat,
    g: Seq<Ty>,
    ht: HeapTys,
) -> (ht2: HeapTys)
    requires
        s is Move,
        stm_ok(s, c, n, g),
        state_has(c, n, ht, env, g),
    ensures
        grows(ht, ht2),
        ends_has(s, env, fuel, mode, fs, c, n, g, ht2),
{
    match s {
        Stm::Move(t, e) => {
            if let Ev::Val(v) = eval(e, env, mode) {
                // { an integer temporary: the pointers are as they were }
                lemma_set_temp_frame(env, t, v);
                lemma_temps_same(ht, env, set_temp(env, t, v), g);
            }
            ht
        },
        _ => ht,
    }
}

proof fn lemma_pmove_has(
    s: Stm,
    env: Env,
    fuel: nat,
    mode: Mode,
    fs: Seq<Fun>,
    c: Cert,
    n: nat,
    g: Seq<Ty>,
    ht: HeapTys,
) -> (ht2: HeapTys)
    requires
        s is PMove,
        stm_ok(s, c, n, g),
        state_has(c, n, ht, env, g),
    ensures
        grows(ht, ht2),
        ends_has(s, env, fuel, mode, fs, c, n, g, ht2),
{
    match s {
        Stm::PMove(x, p) => {
            let t = ptr_ty(g, x)->Some_0;
            lemma_p_has(p, t, c, n, g, ht, env, mode);
            if let PEv::Val(y) = peval(p, env, mode) {
                // { x now holds y, of its type }
                lemma_give_has(env, Some(Dst::Ptr(x)), Val::Ptr(y), t, g, ht);
            }
            ht
        },
        _ => ht,
    }
}

proof fn lemma_store_has(
    s: Stm,
    env: Env,
    fuel: nat,
    mode: Mode,
    fs: Seq<Fun>,
    c: Cert,
    n: nat,
    g: Seq<Ty>,
    ht: HeapTys,
) -> (ht2: HeapTys)
    requires
        s is Store,
        stm_ok(s, c, n, g),
        state_has(c, n, ht, env, g),
    ensures
        grows(ht, ht2),
        ends_has(s, env, fuel, mode, fs, c, n, g, ht2),
{
    match s {
        Stm::Store(a, v) => {
            let t = addr_ty(a, c, n, g)->Some_0;
            lemma_addr_has(a, t, c, n, g, ht, env, mode);
            lemma_arg_has(v, t, c, n, g, ht, env, mode);
            if let LEv::Loc(l) = eval_addr(a, env, mode) {
                if let VEv::Val(x) = eval_arg(v, env, mode) {
                    // { a word of type t gets a value of type t }
                    lemma_write_has(c, ht, env.mem, l, x, t);
                    let env2 = with_mem(env, write_loc(env.mem, l, x));
                    lemma_temps_same(ht, env, env2, g);
                }
            }
            ht
        },
        _ => ht,
    }
}

proof fn lemma_seq_has(
    s: Stm,
    env: Env,
    fuel: nat,
    mode: Mode,
    fs: Seq<Fun>,
    c: Cert,
    n: nat,
    g: Seq<Ty>,
    ht: HeapTys,
) -> (ht2: HeapTys)
    requires
        s is Seq,
        stm_ok(s, c, n, g),
        funs_have(fs, c, n),
        state_has(c, n, ht, env, g),
    ensures
        grows(ht, ht2),
        ends_has(s, env, fuel, mode, fs, c, n, g, ht2),
    decreases fuel, s, 0nat,
{
    match s {
        Stm::Seq(a, b) => {
            let ht1 = lemma_exec_has(*a, env, fuel, mode, fs, c, n, g, ht);
            if let Outcome::Done(env1) = exec(*a, env, fuel, mode, fs) {
                // { b starts in env1, which agrees with ht1 }
                let ht2 =
                    lemma_exec_has(*b, env1, fuel, mode, fs, c, n, g, ht1);
                lemma_grows_trans(ht, ht1, ht2);
                ht2
            } else {
                ht1
            }
        },
        _ => ht,
    }
}

proof fn lemma_if_has(
    s: Stm,
    env: Env,
    fuel: nat,
    mode: Mode,
    fs: Seq<Fun>,
    c: Cert,
    n: nat,
    g: Seq<Ty>,
    ht: HeapTys,
) -> (ht2: HeapTys)
    requires
        s is If,
        stm_ok(s, c, n, g),
        funs_have(fs, c, n),
        state_has(c, n, ht, env, g),
    ensures
        grows(ht, ht2),
        ends_has(s, env, fuel, mode, fs, c, n, g, ht2),
    decreases fuel, s, 0nat,
{
    match s {
        Stm::If(e, a, b) => {
            if let Ev::Val(v) = eval(e, env, mode) {
                if v != 0 {
                    lemma_exec_has(*a, env, fuel, mode, fs, c, n, g, ht)
                } else {
                    lemma_exec_has(*b, env, fuel, mode, fs, c, n, g, ht)
                }
            } else {
                ht
            }
        },
        _ => ht,
    }
}

proof fn lemma_while_has(
    s: Stm,
    env: Env,
    fuel: nat,
    mode: Mode,
    fs: Seq<Fun>,
    c: Cert,
    n: nat,
    g: Seq<Ty>,
    ht: HeapTys,
) -> (ht2: HeapTys)
    requires
        s is While,
        stm_ok(s, c, n, g),
        funs_have(fs, c, n),
        state_has(c, n, ht, env, g),
    ensures
        grows(ht, ht2),
        ends_has(s, env, fuel, mode, fs, c, n, g, ht2),
    decreases fuel, s, 0nat,
{
    match s {
        Stm::While(e, b) => {
            // { the body runs on a condition other than 0, with fuel left }
            let ev = eval(e, env, mode);
            if ev is Val && ev != Ev::Val(0) && fuel > 0 {
                let f1 = (fuel - 1) as nat;
                let ht1 = lemma_exec_has(*b, env, f1, mode, fs, c, n, g, ht);
                if let Outcome::Done(env1) = exec(*b, env, f1, mode, fs) {
                    // { the next iteration starts in env1 }
                    let ht2 =
                        lemma_exec_has(s, env1, f1, mode, fs, c, n, g, ht1);
                    lemma_grows_trans(ht, ht1, ht2);
                    ht2
                } else {
                    ht1
                }
            } else {
                ht
            }
        },
        _ => ht,
    }
}

proof fn lemma_call_has(
    s: Stm,
    env: Env,
    fuel: nat,
    mode: Mode,
    fs: Seq<Fun>,
    c: Cert,
    n: nat,
    g: Seq<Ty>,
    ht: HeapTys,
) -> (ht2: HeapTys)
    requires
        s is Call,
        stm_ok(s, c, n, g),
        funs_have(fs, c, n),
        state_has(c, n, ht, env, g),
    ensures
        grows(ht, ht2),
        ends_has(s, env, fuel, mode, fs, c, n, g, ht2),
    decreases fuel, s, 0nat,
{
    match s {
        Stm::Call(d, k, a) => {
            let evs = eval_args(a, env, mode);
            if evs is Vals && fuel > 0 {
                let vs = evs->Vals_0;
                let (fun, ft) = (fs[k as int], c.funs@[k as int]);
                let f1 = (fuel - 1) as nat;
                // { the callee has the types ft }
                assert(fun_ok(fun, ft, c, n));
                // { the callee starts in a state of its own types }
                lemma_args_has(a, ft.params@, c, n, g, ht, env, mode);
                lemma_entry_has(fun, ft, vs, env, c, n, ht);
                let env0 = entry(fun, vs, env);
                let g1 = ft.ptrs@;
                let body = fun.body;
                let ht1 =
                    lemma_exec_has(body, env0, f1, mode, fs, c, n, g1, ht);
                if let Some(env1) = end_env(exec(body, env0, f1, mode, fs)) {
                    // { and returns to one of the caller's }
                    lemma_returned_has(
                        fun, ft, env, d, env1, mode, c, n, g, ht, ht1,
                    );
                }
                ht1
            } else {
                ht
            }
        },
        _ => ht,
    }
}

proof fn lemma_rtcall_has(
    s: Stm,
    env: Env,
    fuel: nat,
    mode: Mode,
    fs: Seq<Fun>,
    c: Cert,
    n: nat,
    g: Seq<Ty>,
    ht: HeapTys,
) -> (ht2: HeapTys)
    requires
        s is RtCall,
        stm_ok(s, c, n, g),
        state_has(c, n, ht, env, g),
    ensures
        grows(ht, ht2),
        ends_has(s, env, fuel, mode, fs, c, n, g, ht2),
{
    match s {
        Stm::RtCall(d, f, a) => {
            if let Evs::Vals(vs) = eval_args(a, env, mode) {
                lemma_rt_has(f, d, a, vs, env, mode, c, n, g, ht)
            } else {
                ht
            }
        },
        _ => ht,
    }
}

// ===== programs ==========================================================

/// The heap typing a program of `n` string literals starts with.
pub open spec fn init_tys(n: nat) -> HeapTys {
    Map::new(Set::range(0, n), |b: Block| Ty::Str)
}

/// A program starts in a well-typed state.
pub proof fn lemma_init_has(p: Prog, c: Cert, input: Seq<u8>)
    ensures
        state_has(
            c,
            p.strs@.len(),
            init_tys(p.strs@.len()),
            init_env(p, input),
            c.main@,
        ),
{
    let n = p.strs@.len();
    let ht = init_tys(n);
    let env = init_env(p, input);
    vstd::set_lib::range_set_properties(0, n);
    // { literal b is block b, of type Str }
    assert forall|b: Block| #[trigger] ht.dom().contains(b) implies {
        &&& b < env.mem.next
        &&& env.mem.blocks.dom().contains(b)
        &&& obj_has(c, ht, env.mem.blocks[b], ht[b])
    } by {}
    // { no pointer temporary is set yet: each reads nil }
    assert forall|x: Temp| #[trigger] temp_has(ht, env, c.main@, x) by {}
}

/// A well-typed program that ends, normally, ends in a well-typed state.
pub proof fn theorem_shapes_sound(
    p: Prog,
    c: Cert,
    input: Seq<u8>,
    fuel: nat,
    mode: Mode,
)
    requires
        shapes_ok(p, c),
    ensures
        end_env(exec(p.main, init_env(p, input), fuel, mode, p.funs@))
            matches Some(env) ==> exists|ht: HeapTys|
            state_has(c, p.strs@.len(), ht, env, c.main@),
{
    let n = p.strs@.len();
    let env0 = init_env(p, input);
    lemma_init_has(p, c, input);
    let ht = lemma_exec_has(
        p.main,
        env0,
        fuel,
        mode,
        p.funs@,
        c,
        n,
        c.main@,
        init_tys(n),
    );
    if let Some(env) = end_env(exec(p.main, env0, fuel, mode, p.funs@)) {
        assert(state_has(c, n, ht, env, c.main@));
    }
}

} // verus!
