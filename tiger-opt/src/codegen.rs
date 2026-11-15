//! Verified translation from the IR to the LLVM model (`lir`): expressions,
//! and straight-line statements to one basic block.
//!
//! `theorem_block_correct` shows that the block does what the IR does, or
//! runs out of memory, and that it has no undefined behaviour.  The proofs are
//! Hoare triples (`exp_code_ok`, `stm_code_ok`).  A call of a Tiger function
//! ends a basic block, so `cfg.rs` compiles it.

use crate::ir::*;
#[allow(unused_imports)] // used only in specifications and proofs
use crate::layout::*;
use crate::lir::*;
use crate::sem::*;
#[allow(unused_imports)] // used only in specifications and proofs
use crate::shape::*;
#[allow(unused_imports)] // used only in specifications and proofs
use crate::shape_sound::*;
#[allow(unused_imports)] // used only in specifications and proofs
use alloc::boxed::Box;
use alloc::vec;
use alloc::vec::Vec;
#[allow(unused_imports)] // used only in specifications and proofs
use vstd::arithmetic::div_mod::*;
use vstd::prelude::*;

verus! {

// ===== registers ========================================================

/// All temporaries of `e` are below `n`.
pub open spec fn exp_below(e: Exp, n: Reg) -> bool
    decreases e,
{
    match e {
        Exp::Const(_) => true,
        Exp::Temp(t) => t < n,
        Exp::BinOp(_, a, b) => exp_below(*a, n) && exp_below(*b, n),
        Exp::Load(a) => addr_below(*a, n),
        Exp::PtrEq(p, q) => pexp_below(*p, n) && pexp_below(*q, n),
    }
}

/// All temporaries of `p` are below `n`.
pub open spec fn pexp_below(p: PExp, n: Reg) -> bool
    decreases p,
{
    match p {
        PExp::Temp(x) => x < n,
        PExp::Load(a) => addr_below(*a, n),
        _ => true,
    }
}

/// All temporaries of `a` are below `n`.
pub open spec fn addr_below(a: Addr, n: Reg) -> bool
    decreases a,
{
    match a {
        Addr::Field(p, _) => pexp_below(p, n),
        Addr::Elem(p, i) => pexp_below(p, n) && exp_below(i, n),
    }
}

/// All temporaries of argument `a` are below `n`.
pub open spec fn arg_below(a: Arg, n: Reg) -> bool {
    match a {
        Arg::Int(e) => exp_below(e, n),
        Arg::Ptr(p) => pexp_below(p, n),
    }
}

pub open spec fn args_below(a: Args, n: Reg) -> bool
    decreases a,
{
    match a {
        Args::Nil => true,
        Args::Cons(x, r) => arg_below(x, n) && args_below(*r, n),
    }
}

/// No result, or a temporary below `n`.
pub open spec fn dst_below(d: Option<Dst>, n: Reg) -> bool {
    match d {
        Some(Dst::Int(t)) => t < n,
        Some(Dst::Ptr(x)) => x < n,
        None => true,
    }
}

pub open spec fn stm_below(s: Stm, n: Reg) -> bool
    decreases s,
{
    match s {
        Stm::Nop => true,
        Stm::Move(t, e) => t < n && exp_below(e, n),
        Stm::PMove(x, p) => x < n && pexp_below(p, n),
        Stm::Store(a, v) => addr_below(a, n) && arg_below(v, n),
        Stm::Seq(a, b) => stm_below(*a, n) && stm_below(*b, n),
        Stm::If(c, a, b) => {
            exp_below(c, n) && stm_below(*a, n) && stm_below(*b, n)
        },
        Stm::While(c, b) => exp_below(c, n) && stm_below(*b, n),
        Stm::Break(_) => true,
        Stm::Call(d, _, a) => dst_below(d, n) && args_below(a, n),
        Stm::RtCall(d, _, a) => dst_below(d, n) && args_below(a, n),
    }
}

pub open spec fn opd_below(o: Opd, n: Reg) -> bool {
    match o {
        Opd::Reg(r) => r < n,
        Opd::Imm(_) => true,
    }
}

pub open spec fn popd_below(o: POpd, n: Reg) -> bool {
    match o {
        POpd::Reg(r) => r < n,
        _ => true,
    }
}

pub proof fn lemma_exp_below_mono(e: Exp, n: Reg, m: Reg)
    requires
        exp_below(e, n),
        n <= m,
    ensures
        exp_below(e, m),
    decreases e,
{
    match e {
        Exp::BinOp(_, a, b) => {
            lemma_exp_below_mono(*a, n, m);
            lemma_exp_below_mono(*b, n, m);
        },
        Exp::Load(a) => lemma_addr_below_mono(*a, n, m),
        Exp::PtrEq(p, q) => {
            lemma_pexp_below_mono(*p, n, m);
            lemma_pexp_below_mono(*q, n, m);
        },
        _ => {},
    }
}

pub proof fn lemma_pexp_below_mono(p: PExp, n: Reg, m: Reg)
    requires
        pexp_below(p, n),
        n <= m,
    ensures
        pexp_below(p, m),
    decreases p,
{
    if let PExp::Load(a) = p {
        lemma_addr_below_mono(*a, n, m);
    }
}

pub proof fn lemma_addr_below_mono(a: Addr, n: Reg, m: Reg)
    requires
        addr_below(a, n),
        n <= m,
    ensures
        addr_below(a, m),
    decreases a,
{
    match a {
        Addr::Field(p, _) => lemma_pexp_below_mono(p, n, m),
        Addr::Elem(p, i) => {
            lemma_pexp_below_mono(p, n, m);
            lemma_exp_below_mono(i, n, m);
        },
    }
}

pub proof fn lemma_arg_below_mono(a: Arg, n: Reg, m: Reg)
    requires
        arg_below(a, n),
        n <= m,
    ensures
        arg_below(a, m),
{
    match a {
        Arg::Int(e) => lemma_exp_below_mono(e, n, m),
        Arg::Ptr(p) => lemma_pexp_below_mono(p, n, m),
    }
}

proof fn lemma_args_below_mono(a: Args, n: Reg, m: Reg)
    requires
        args_below(a, n),
        n <= m,
    ensures
        args_below(a, m),
    decreases a,
{
    if let Args::Cons(x, r) = a {
        lemma_arg_below_mono(x, n, m);
        lemma_args_below_mono(*r, n, m);
    }
}

pub proof fn lemma_stm_below_mono(s: Stm, n: Reg, m: Reg)
    requires
        stm_below(s, n),
        n <= m,
    ensures
        stm_below(s, m),
    decreases s,
{
    match s {
        Stm::Move(_, e) => lemma_exp_below_mono(e, n, m),
        Stm::PMove(_, p) => lemma_pexp_below_mono(p, n, m),
        Stm::Store(a, v) => {
            lemma_addr_below_mono(a, n, m);
            lemma_arg_below_mono(v, n, m);
        },
        Stm::Seq(a, b) => {
            lemma_stm_below_mono(*a, n, m);
            lemma_stm_below_mono(*b, n, m);
        },
        Stm::If(c, a, b) => {
            lemma_exp_below_mono(c, n, m);
            lemma_stm_below_mono(*a, n, m);
            lemma_stm_below_mono(*b, n, m);
        },
        Stm::While(c, b) => {
            lemma_exp_below_mono(c, n, m);
            lemma_stm_below_mono(*b, n, m);
        },
        Stm::Call(_, _, a) => lemma_args_below_mono(a, n, m),
        Stm::RtCall(_, _, a) => lemma_args_below_mono(a, n, m),
        _ => {},
    }
}

proof fn lemma_opd_in_range(o: Opd, st: LState, w: Width)
    ensures
        in_range(opd_val(o, st, w), w),
{
    match o {
        Opd::Reg(r) => {
            if st.ints.dom().contains(r) {
                lemma_wrap_in_range(st.ints[r] as int, w);
            }
        },
        Opd::Imm(c) => lemma_wrap_in_range(c as int, w),
    }
}

/// The immediates code generation uses read as themselves.
proof fn lemma_small_imms(st: LState, w: Width)
    ensures
        opd_val(Opd::Imm(0), st, w) == 0,
        opd_val(Opd::Imm(1), st, w) == 1,
        opd_val(Opd::Imm(-1i64), st, w) == -1,
{
    lemma_wrap_id(0, w);
    lemma_wrap_id(1, w);
    lemma_wrap_id(-1, w);
}

// ===== Hoare rules for instructions =====================================

/// `{ same_below(st0, ·, n) }  is[k] writes v to d
///  { d = v, same_below(st0, ·, n) }`
///
/// For any instruction whose effect is to write `v` to a scratch register
/// `d >= n`: afterwards `d` reads `v`, every other register reads as
/// before, the heap and the world are unchanged, and so are operands below
/// `n`.
proof fn rule_write(
    is: Seq<Instr>,
    k: int,
    d: Reg,
    v: int,
    st0: LState,
    st: LState,
    n: Reg,
    w: Width,
) -> (st2: LState)
    requires
        0 <= k < is.len(),
        step(is[k], st, w) == LRes::Ok(set_reg(st, d, v)),
        in_range(v, w),
        d >= n,
        same_below(st0, st, n, w),
    ensures
        run(from(is, k), st, w) == run(from(is, k + 1), st2, w),
        read_reg(st2, d, w) == v,
        forall|r: Reg|
            r != d ==> #[trigger] read_reg(st2, r, w) == read_reg(st, r, w),
        forall|o: Opd| opd_below(o, n) ==> #[trigger] opd_val(o, st2, w)
            == opd_val(o, st, w),
        same_below(st0, st2, n, w),
{
    lemma_run_from(is, k, st, w);
    lemma_wrap_id(v, w);
    lemma_set_reg(st, d, v, w);
    let st2 = set_reg(st, d, v);
    assert forall|r: Reg| r < n implies #[trigger] read_reg(st0, r, w)
        == read_reg(st2, r, w) by {
        assert(read_reg(st0, r, w) == read_reg(st, r, w));
    }
    assert forall|r: Reg| r < n implies #[trigger] read_preg(st0, r)
        == read_preg(st2, r) by {
        assert(read_preg(st0, r) == read_preg(st, r));
    }
    st2
}

/// `{ same_below(st0, ·, n) }  is[k] writes v to d, v2 to d2
///  { d = v, d2 = v2, same_below(st0, ·, n) }`
proof fn rule_write2(
    is: Seq<Instr>,
    k: int,
    d: Reg,
    v: int,
    d2: Reg,
    v2: int,
    st0: LState,
    st: LState,
    n: Reg,
    w: Width,
) -> (st2: LState)
    requires
        0 <= k < is.len(),
        step(is[k], st, w) == LRes::Ok(set_reg(set_reg(st, d, v), d2, v2)),
        in_range(v, w),
        in_range(v2, w),
        d >= n,
        d2 >= n,
        d != d2,
        same_below(st0, st, n, w),
    ensures
        run(from(is, k), st, w) == run(from(is, k + 1), st2, w),
        read_reg(st2, d, w) == v,
        read_reg(st2, d2, w) == v2,
        forall|r: Reg|
            r != d && r != d2 ==> #[trigger] read_reg(st2, r, w) == read_reg(
                st,
                r,
                w,
            ),
        forall|o: Opd| opd_below(o, n) ==> #[trigger] opd_val(o, st2, w)
            == opd_val(o, st, w),
        same_below(st0, st2, n, w),
{
    lemma_run_from(is, k, st, w);
    lemma_wrap_id(v, w);
    lemma_wrap_id(v2, w);
    lemma_set_reg(st, d, v, w);
    lemma_set_reg(set_reg(st, d, v), d2, v2, w);
    let st2 = set_reg(set_reg(st, d, v), d2, v2);
    assert forall|r: Reg| r < n implies #[trigger] read_reg(st0, r, w)
        == read_reg(st2, r, w) by {
        assert(read_reg(st0, r, w) == read_reg(st, r, w));
    }
    assert forall|r: Reg| r < n implies #[trigger] read_preg(st0, r)
        == read_preg(st2, r) by {
        assert(read_preg(st0, r) == read_preg(st, r));
    }
    st2
}

/// `{ same_below(st0, ·, n) }  is[k] writes x to pointer register d
///  { d = x, same_below(st0, ·, n) }`
///
/// As `rule_write`, for a pointer register; the integer registers are
/// unchanged.
proof fn rule_pwrite(
    is: Seq<Instr>,
    k: int,
    d: Reg,
    x: Ptr,
    st0: LState,
    st: LState,
    n: Reg,
    w: Width,
) -> (st2: LState)
    requires
        0 <= k < is.len(),
        step(is[k], st, w) == LRes::Ok(set_preg(st, d, x)),
        d >= n,
        same_below(st0, st, n, w),
    ensures
        run(from(is, k), st, w) == run(from(is, k + 1), st2, w),
        read_preg(st2, d) == x,
        st2.ints == st.ints,
        same_below(st0, st2, n, w),
{
    lemma_run_from(is, k, st, w);
    lemma_set_preg(st, d, x);
    let st2 = set_preg(st, d, x);
    assert forall|r: Reg| r < n implies #[trigger] read_reg(st0, r, w)
        == read_reg(st2, r, w) by {
        assert(read_reg(st0, r, w) == read_reg(st, r, w));
    }
    assert forall|r: Reg| r < n implies #[trigger] read_preg(st0, r)
        == read_preg(st2, r) by {
        assert(read_preg(st0, r) == read_preg(st, r));
    }
    st2
}

/// `{ c = 0 } guard c, f { }`  and  `{ c != 0 } guard c, f { fault f }`
proof fn rule_guard(
    is: Seq<Instr>,
    k: int,
    c: Opd,
    f: Fault,
    st: LState,
    w: Width,
)
    requires
        0 <= k < is.len(),
        is[k] == Instr::Guard(c, f),
    ensures
        run(from(is, k), st, w) == if opd_val(c, st, w) != 0 {
            LRes::Fault(f, st.world)
        } else {
            run(from(is, k + 1), st, w)
        },
{
    lemma_run_from(is, k, st, w);
}

// ===== triples for code =================================================

/// The Hoare triple of code that computes a value, for one start state
/// `st`:
///
/// - if `r` is a value `v`:  `{ st } is { o = v, same_below(st, ·, n) }`
/// - if `r` is a fault `f`:  `{ st } is { fault f }`, in `st`'s world
///
/// Either way the code has no undefined behaviour.
pub open spec fn computes(
    is: Seq<Instr>,
    st: LState,
    o: Opd,
    r: Ev,
    n: Reg,
    w: Width,
) -> bool {
    match r {
        Ev::Val(v) => {
            &&& run(is, st, w) is Ok
            &&& opd_val(o, run(is, st, w)->Ok_0, w) == v
            &&& same_below(st, run(is, st, w)->Ok_0, n, w)
        },
        Ev::Err(f) => run(is, st, w) == LRes::Fault(f, st.world),
    }
}

/// From every machine state that agrees below `base` with a state of the
/// IR in which `e` is well-typed, `is` computes `e` into `o` and keeps the
/// registers below `n`.
pub open spec fn exp_computes(
    e: Exp,
    is: Seq<Instr>,
    o: Opd,
    base: Reg,
    n: Reg,
    mode: Mode,
) -> bool {
    let w = mode.width;
    forall|cert: Cert, lits: nat, g: Seq<Ty>, ht: HeapTys, env: Env,
        st: LState|
        #![trigger agree(cert, lits, g, ht, env, st, base, w)]
        exp_ok(e, cert, lits, g) && agree(cert, lits, g, ht, env, st, base, w)
            ==> computes(is, st, o, eval(e, env, mode), n, w)
}

/// `is` computes `e` into `o` (`exp_computes`); the temporaries of `e` are
/// below `base`, and the scratch registers from `n` up to `n2`.
pub open spec fn exp_code_ok(
    e: Exp,
    is: Seq<Instr>,
    o: Opd,
    base: Reg,
    n: Reg,
    n2: Reg,
    mode: Mode,
) -> bool {
    &&& base <= n <= n2
    &&& opd_below(o, n2)
    &&& exp_computes(e, is, o, base, n, mode)
}

/// The Hoare triple of code that computes a pointer, for one start state
/// `st`:
///
/// - if `r` is a pointer `x`:  `{ st } is { o = x, same_below(st, ·, n) }`
/// - if `r` is a fault `f`:    `{ st } is { fault f }`
pub open spec fn pcomputes(
    is: Seq<Instr>,
    st: LState,
    o: POpd,
    r: PEv,
    n: Reg,
    w: Width,
) -> bool {
    match r {
        PEv::Val(x) => {
            &&& run(is, st, w) is Ok
            &&& popd_val(o, run(is, st, w)->Ok_0) == x
            &&& same_below(st, run(is, st, w)->Ok_0, n, w)
        },
        PEv::Err(f) => run(is, st, w) == LRes::Fault(f, st.world),
    }
}

/// Pointer expression `p` is well-typed: it is `nil`, or has a type.
pub open spec fn p_ok(p: PExp, c: Cert, n: nat, g: Seq<Ty>) -> bool {
    p is Nil || pty(p, c, n, g) is Some
}

/// From every machine state that agrees below `base` with a state of the
/// IR in which `p` is well-typed, `is` computes `p` into `o` and keeps the
/// registers below `n`.
pub open spec fn pexp_computes(
    p: PExp,
    is: Seq<Instr>,
    o: POpd,
    base: Reg,
    n: Reg,
    mode: Mode,
) -> bool {
    let w = mode.width;
    forall|cert: Cert, lits: nat, g: Seq<Ty>, ht: HeapTys, env: Env,
        st: LState|
        #![trigger agree(cert, lits, g, ht, env, st, base, w)]
        p_ok(p, cert, lits, g) && agree(cert, lits, g, ht, env, st, base, w)
            ==> pcomputes(is, st, o, peval(p, env, mode), n, w)
}

/// `is` computes `p` into `o` (`pexp_computes`); the temporaries of `p`
/// are below `base`, and the scratch registers from `n` up to `n2`.
pub open spec fn pexp_code_ok(
    p: PExp,
    is: Seq<Instr>,
    o: POpd,
    base: Reg,
    n: Reg,
    n2: Reg,
    mode: Mode,
) -> bool {
    &&& base <= n <= n2
    &&& popd_below(o, n2)
    &&& pexp_computes(p, is, o, base, n, mode)
}

/// The Hoare triple of address code, for one start state `st`, under
/// certificate `c` and heap typing `ht`:
///
/// - if `r` is a place `l`:  `{ st } is { po, off point to the word of l
///   in the heap (lay_loc), same_below(st, ·, n) }`
/// - if `r` is a fault `f`:  `{ st } is { fault f }`
pub open spec fn finds(
    is: Seq<Instr>,
    st: LState,
    po: POpd,
    off: Opd,
    r: LEv,
    c: Cert,
    ht: HeapTys,
    n: Reg,
    w: Width,
) -> bool {
    match r {
        LEv::Loc(l) => {
            let st2 = run(is, st, w)->Ok_0;
            &&& run(is, st, w) is Ok
            &&& word_at(st2.heap, popd_val(po, st2), opd_val(off, st2, w), w)
                == Some(lay_loc(c, ht, l))
            &&& same_below(st, st2, n, w)
        },
        LEv::Err(f) => run(is, st, w) == LRes::Fault(f, st.world),
    }
}

/// From every machine state that agrees below `base` with a state of the
/// IR in which `a` is well-typed, `is` finds `a` into `po` and `off`, and
/// keeps the registers below `n`.
pub open spec fn addr_computes(
    a: Addr,
    is: Seq<Instr>,
    po: POpd,
    off: Opd,
    base: Reg,
    n: Reg,
    mode: Mode,
) -> bool {
    let w = mode.width;
    forall|cert: Cert, lits: nat, g: Seq<Ty>, ht: HeapTys, env: Env,
        st: LState|
        #![trigger agree(cert, lits, g, ht, env, st, base, w)]
        addr_ty(a, cert, lits, g) is Some && agree(
            cert,
            lits,
            g,
            ht,
            env,
            st,
            base,
            w,
        ) ==> finds(is, st, po, off, eval_addr(a, env, mode), cert, ht, n, w)
}

/// `is` finds `a` into `po` and `off` (`addr_computes`); the temporaries of
/// `a` are below `base`, and the scratch registers from `n` up to `n2`.
pub open spec fn addr_code_ok(
    a: Addr,
    is: Seq<Instr>,
    po: POpd,
    off: Opd,
    base: Reg,
    n: Reg,
    n2: Reg,
    mode: Mode,
) -> bool {
    &&& base <= n <= n2
    &&& popd_below(po, n2)
    &&& opd_below(off, n2)
    &&& addr_computes(a, is, po, off, base, n, mode)
}

/// `is` computes `oa op ob` into `o` (operands below `n`), from every
/// state, using scratch registers from `n` up to `n2`.
pub open spec fn op_code_ok(
    op: BinOp,
    is: Seq<Instr>,
    oa: Opd,
    ob: Opd,
    o: Opd,
    n: Reg,
    n2: Reg,
    mode: Mode,
) -> bool {
    let w = mode.width;
    &&& n <= n2
    &&& opd_below(o, n2)
    &&& forall|st: LState| #[trigger]
        computes(
            is,
            st,
            o,
            eval_binop(op, opd_val(oa, st, w), opd_val(ob, st, w), mode),
            n,
            w,
        )
}

// ===== operator code ====================================================

// The operator proofs keep `wrap` folded (`hide(wrap)`).  Its definition is
// a `%` by a modulus that depends on `W`.  A proof that unfolds it at each
// state is slow, and unrelated changes in the query can break it.  Lemmas
// such as `lemma_wrap_id` and `lemma_wrap_in_range` give the facts.

/// Code for `+ - *`: an instruction without `nsw` when overflow wraps; the
/// overflow intrinsic and a guard when it traps.
pub open spec fn arith_seq(
    aop: Arith,
    oa: Opd,
    ob: Opd,
    d: Reg,
    mode: Mode,
) -> Seq<Instr> {
    match mode.overflow {
        Overflow::Wrap => seq![Instr::Bin(aop, d, oa, ob)],
        Overflow::Trap => seq![
            Instr::BinOvf(aop, d, (d + 1) as Reg, oa, ob),
            Instr::Guard(Opd::Reg((d + 1) as Reg), Fault::Overflow),
        ],
    }
}

pub open spec fn arith_of(op: BinOp, aop: Arith) -> bool {
    ||| op == BinOp::Add && aop == Arith::Add
    ||| op == BinOp::Sub && aop == Arith::Sub
    ||| op == BinOp::Mul && aop == Arith::Mul
}

proof fn lemma_arith_code(
    op: BinOp,
    aop: Arith,
    oa: Opd,
    ob: Opd,
    d: Reg,
    n: Reg,
    mode: Mode,
)
    requires
        arith_of(op, aop),
        opd_below(oa, n),
        opd_below(ob, n),
        d >= n,
        d + 2 <= u32::MAX,
    ensures
        op_code_ok(
            op,
            arith_seq(aop, oa, ob, d, mode),
            oa,
            ob,
            Opd::Reg(d),
            n,
            (d + 2) as Reg,
            mode,
        ),
{
    hide(wrap);
    let w = mode.width;
    let c = arith_seq(aop, oa, ob, d, mode);
    assert forall|st: LState| #[trigger]
        computes(
            c,
            st,
            Opd::Reg(d),
            eval_binop(op, opd_val(oa, st, w), opd_val(ob, st, w), mode),
            n,
            w,
        ) by {
        let (x, y) = (opd_val(oa, st, w), opd_val(ob, st, w));
        let r = arith(aop, x, y);
        lemma_from_ends(c, st, w);
        lemma_wrap_in_range(r, w);
        lemma_same_refl(st, n, w);
        match mode.overflow {
            Overflow::Wrap => {
                // { oa = x, ob = y }
                lemma_finish_wrap(r, mode);
                let s1 = rule_write(c, 0, d, wrap(r, w), st, st, n, w);
                // { d = wrap(x op y) }       = x op y, as the IR wraps
                lemma_from_ends(c, s1, w);
            },
            Overflow::Trap => {
                // { oa = x, ob = y }
                let ov = (d + 1) as Reg;
                let b = bool_val(!in_range(r, w));
                let s1 = rule_write2(c, 0, d, wrap(r, w), ov, b, st, st, n, w);
                // { d = wrap(x op y), ov = [x op y overflows] }
                rule_guard(c, 1, Opd::Reg(ov), Fault::Overflow, s1, w);
                // overflow: fault Overflow, as the IR does;
                // otherwise { d = x op y }
                lemma_from_ends(c, s1, w);
                if in_range(r, w) {
                    lemma_wrap_id(r, w);
                }
            },
        }
    }
}

pub open spec fn pred_of(op: BinOp, p: Pred) -> bool {
    ||| op == BinOp::Lt && p == Pred::Slt
    ||| op == BinOp::Le && p == Pred::Sle
    ||| op == BinOp::Eq && p == Pred::Eq
    ||| op == BinOp::Ne && p == Pred::Ne
}

proof fn lemma_cmp_code(
    op: BinOp,
    p: Pred,
    oa: Opd,
    ob: Opd,
    d: Reg,
    n: Reg,
    mode: Mode,
)
    requires
        pred_of(op, p),
        opd_below(oa, n),
        opd_below(ob, n),
        d >= n,
        d < u32::MAX,
    ensures
        op_code_ok(
            op,
            seq![Instr::Cmp(p, d, oa, ob)],
            oa,
            ob,
            Opd::Reg(d),
            n,
            (d + 1) as Reg,
            mode,
        ),
{
    hide(wrap);
    let w = mode.width;
    let c = seq![Instr::Cmp(p, d, oa, ob)];
    assert forall|st: LState| #[trigger]
        computes(
            c,
            st,
            Opd::Reg(d),
            eval_binop(op, opd_val(oa, st, w), opd_val(ob, st, w), mode),
            n,
            w,
        ) by {
        let (x, y) = (opd_val(oa, st, w), opd_val(ob, st, w));
        lemma_from_ends(c, st, w);
        lemma_same_refl(st, n, w);
        // { oa = x, ob = y }
        let s1 = rule_write(c, 0, d, bool_val(pred(p, x, y)), st, st, n, w);
        // { d = [x p y] }
        lemma_from_ends(c, s1, w);
    }
}

/// `x / -1 == -x`.
proof fn lemma_trunc_div_neg_one(x: int)
    ensures
        trunc_div(x, -1) == -x,
{
    lemma_div_by_multiple(abs(x), 1);
}

/// `sdiv` is defined, and its quotient in range, for a divisor that is
/// neither `0` nor `-1`.
proof fn lemma_sdiv_safe(x: int, y: int, w: Width)
    requires
        in_range(x, w),
        in_range(y, w),
        y != 0,
        y != -1,
    ensures
        in_range(trunc_div(x, y), w),
{
    let h = modulus(w) / 2;
    if abs(y) == 1 {
        lemma_div_by_multiple(abs(x), 1);
    } else {
        lemma_div_is_ordered_by_denominator(abs(x), 2, abs(y));
        lemma_div_is_ordered(abs(x), h, 2);
        lemma_div_pos_is_pos(abs(x), abs(y));
    }
}

/// Code for `/`.  Registers from `d`:
///
/// ```text
///   z   = icmp eq b, 0          guard z: DivByZero
///   m   = icmp eq b, -1
///   b1  = select m, 1, b        neither 0 nor -1
///   q   = sdiv a, b1            defined
///   ng  = sub 0, a              (Trap: ssub.with.overflow 0, a -> ng, ov;
///                                      bad = select m, ov, 0;
///                                      guard bad: Overflow)
///   res = select m, ng, q
/// ```
///
/// `x / -1` is computed as `0 - x`, so `MIN / -1` wraps or traps like any
/// other overflow and `sdiv` never sees its undefined cases.
pub open spec fn div_seq(oa: Opd, ob: Opd, d: Reg, mode: Mode) -> Seq<Instr> {
    let (z, m, b1, q, ng, ov, bad, res) = (
        d,
        (d + 1) as Reg,
        (d + 2) as Reg,
        (d + 3) as Reg,
        (d + 4) as Reg,
        (d + 5) as Reg,
        (d + 6) as Reg,
        (d + 7) as Reg,
    );
    match mode.overflow {
        Overflow::Wrap => seq![
            Instr::Cmp(Pred::Eq, z, ob, Opd::Imm(0)),
            Instr::Guard(Opd::Reg(z), Fault::DivByZero),
            Instr::Cmp(Pred::Eq, m, ob, Opd::Imm(-1i64)),
            Instr::Select(b1, Opd::Reg(m), Opd::Imm(1), ob),
            Instr::SDiv(q, oa, Opd::Reg(b1)),
            Instr::Bin(Arith::Sub, ng, Opd::Imm(0), oa),
            Instr::Select(res, Opd::Reg(m), Opd::Reg(ng), Opd::Reg(q)),
        ],
        Overflow::Trap => seq![
            Instr::Cmp(Pred::Eq, z, ob, Opd::Imm(0)),
            Instr::Guard(Opd::Reg(z), Fault::DivByZero),
            Instr::Cmp(Pred::Eq, m, ob, Opd::Imm(-1i64)),
            Instr::Select(b1, Opd::Reg(m), Opd::Imm(1), ob),
            Instr::SDiv(q, oa, Opd::Reg(b1)),
            Instr::BinOvf(Arith::Sub, ng, ov, Opd::Imm(0), oa),
            Instr::Select(bad, Opd::Reg(m), Opd::Reg(ov), Opd::Imm(0)),
            Instr::Guard(Opd::Reg(bad), Fault::Overflow),
            Instr::Select(res, Opd::Reg(m), Opd::Reg(ng), Opd::Reg(q)),
        ],
    }
}

proof fn lemma_div_code(oa: Opd, ob: Opd, d: Reg, n: Reg, mode: Mode)
    requires
        opd_below(oa, n),
        opd_below(ob, n),
        d >= n,
        d + 8 <= u32::MAX,
    ensures
        op_code_ok(
            BinOp::Div,
            div_seq(oa, ob, d, mode),
            oa,
            ob,
            Opd::Reg((d + 7) as Reg),
            n,
            (d + 8) as Reg,
            mode,
        ),
{
    let w = mode.width;
    let c = div_seq(oa, ob, d, mode);
    let o = Opd::Reg((d + 7) as Reg);
    assert forall|st: LState| #[trigger]
        computes(
            c,
            st,
            o,
            eval_binop(
                BinOp::Div,
                opd_val(oa, st, w),
                opd_val(ob, st, w),
                mode,
            ),
            n,
            w,
        ) by {
        lemma_div_code_at(oa, ob, d, n, mode, st);
    }
}

/// Instructions 0-4 of the division code, for a divisor `y != 0`: the
/// zero check passes, and `q` gets `x / y1`, which is in range, where `y1`
/// is `y` with `-1` replaced by `1`.
proof fn lemma_div_head(
    oa: Opd,
    ob: Opd,
    d: Reg,
    n: Reg,
    mode: Mode,
    st: LState,
) -> (s4: LState)
    requires
        opd_below(oa, n),
        opd_below(ob, n),
        d >= n,
        d + 8 <= u32::MAX,
        opd_val(ob, st, mode.width) != 0,
    ensures
        ({
            let w = mode.width;
            let c = div_seq(oa, ob, d, mode);
            let (x, y) = (opd_val(oa, st, w), opd_val(ob, st, w));
            let y1 = if y == -1 {
                1
            } else {
                y
            };
            &&& run(c, st, w) == run(from(c, 5), s4, w)
            &&& read_reg(s4, (d + 1) as Reg, w) == bool_val(y == -1)
            &&& read_reg(s4, (d + 3) as Reg, w) == trunc_div(x, y1)
            &&& in_range(trunc_div(x, y1), w)
            &&& opd_val(oa, s4, w) == x
            &&& same_below(st, s4, n, w)
        }),
{
    hide(wrap);
    let w = mode.width;
    let c = div_seq(oa, ob, d, mode);
    let (z, m, b1, q) = (d, (d + 1) as Reg, (d + 2) as Reg, (d + 3) as Reg);
    let (x, y) = (opd_val(oa, st, w), opd_val(ob, st, w));
    lemma_opd_in_range(oa, st, w);
    lemma_opd_in_range(ob, st, w);
    lemma_from_ends(c, st, w);
    lemma_same_refl(st, n, w);
    // { oa = x, ob = y, y != 0 }
    lemma_small_imms(st, w);
    let s1 = rule_write(c, 0, z, bool_val(y == 0), st, st, n, w);
    // { z = 0 }
    rule_guard(c, 1, Opd::Reg(z), Fault::DivByZero, s1, w);
    // (the guard passes)
    lemma_small_imms(s1, w);
    let s2 = rule_write(c, 2, m, bool_val(y == -1), st, s1, n, w);
    // { m = [y = -1] }
    let y1 = if y == -1 {
        1
    } else {
        y
    };
    lemma_small_imms(s2, w);
    let s3 = rule_write(c, 3, b1, y1, st, s2, n, w);
    // { b1 = y1 },  which is neither 0 nor -1
    lemma_sdiv_safe(x, y1, w);
    let s4 = rule_write(c, 4, q, trunc_div(x, y1), st, s3, n, w);
    // { q = x / y1 },  x / y1 in range     (sdiv is defined)
    s4
}

/// The division code computes `x / y`, faulting on `y = 0` and, when
/// overflow traps, on `MIN / -1`.
proof fn lemma_div_code_at(
    oa: Opd,
    ob: Opd,
    d: Reg,
    n: Reg,
    mode: Mode,
    st: LState,
)
    requires
        opd_below(oa, n),
        opd_below(ob, n),
        d >= n,
        d + 8 <= u32::MAX,
    ensures
        ({
            let w = mode.width;
            computes(
                div_seq(oa, ob, d, mode),
                st,
                Opd::Reg((d + 7) as Reg),
                eval_binop(
                    BinOp::Div,
                    opd_val(oa, st, w),
                    opd_val(ob, st, w),
                    mode,
                ),
                n,
                w,
            )
        }),
{
    hide(wrap);
    let w = mode.width;
    let c = div_seq(oa, ob, d, mode);
    let (z, m, q, ng, ov, bad, res) = (
        d,
        (d + 1) as Reg,
        (d + 3) as Reg,
        (d + 4) as Reg,
        (d + 5) as Reg,
        (d + 6) as Reg,
        (d + 7) as Reg,
    );
    let (x, y) = (opd_val(oa, st, w), opd_val(ob, st, w));
    if y == 0 {
        // { ob = 0 }
        lemma_from_ends(c, st, w);
        lemma_small_imms(st, w);
        lemma_same_refl(st, n, w);
        let s1 = rule_write(c, 0, z, 1, st, st, n, w);
        // { z = 1 }
        rule_guard(c, 1, Opd::Reg(z), Fault::DivByZero, s1, w);
        // fault DivByZero, as the IR does
        return ;
    }
    let s4 = lemma_div_head(oa, ob, d, n, mode, st);
    // { oa = x, m = [y = -1], q = x / y1 },  x / y1 in range
    lemma_opd_in_range(oa, st, w);
    lemma_trunc_div_neg_one(x);
    lemma_wrap_in_range(-x, w);
    if in_range(-x, w) {
        lemma_wrap_id(-x, w);
    }
    lemma_small_imms(s4, w);
    match mode.overflow {
        Overflow::Wrap => {
            let s5 = rule_write(c, 5, ng, wrap(-x, w), st, s4, n, w);
            // { ng = wrap(-x) }
            let v = if y == -1 {
                wrap(-x, w)
            } else {
                trunc_div(x, y)
            };
            let s6 = rule_write(c, 6, res, v, st, s5, n, w);
            // { res = (y = -1 ? wrap(-x) : x / y) }
            //   = x / y wrapped, as in the IR
            lemma_from_ends(c, s6, w);
            lemma_finish_wrap(trunc_div(x, y), mode);
        },
        Overflow::Trap => {
            let b = bool_val(!in_range(-x, w));
            let s5 = rule_write2(c, 5, ng, wrap(-x, w), ov, b, st, s4, n, w);
            // { ng = wrap(-x), ov = [-x overflows] }
            let bv = if y == -1 {
                b
            } else {
                0
            };
            lemma_small_imms(s5, w);
            let s6 = rule_write(c, 6, bad, bv, st, s5, n, w);
            // { bad = [y = -1 and -x overflows] }
            rule_guard(c, 7, Opd::Reg(bad), Fault::Overflow, s6, w);
            // bad: fault Overflow, as the IR does for MIN / -1
            if bv == 0 {
                let v = if y == -1 {
                    -x
                } else {
                    trunc_div(x, y)
                };
                let s7 = rule_write(c, 8, res, v, st, s6, n, w);
                // { res = x / y }, as in the IR
                lemma_from_ends(c, s7, w);
            }
        },
    }
}

// ===== expression code ==================================================

/// A constant needs no code: it is an immediate.
proof fn lemma_const_code(k: i64, base: Reg, n: Reg, mode: Mode)
    requires
        base <= n,
    ensures
        exp_code_ok(
            Exp::Const(k),
            Seq::empty(),
            Opd::Imm(k),
            base,
            n,
            n,
            mode,
        ),
{
    let w = mode.width;
    let (e, none) = (Exp::Const(k), Seq::<Instr>::empty());
    assert forall|cert: Cert, lits: nat, g: Seq<Ty>, ht: HeapTys, env: Env,
        st: LState|
        #![trigger agree(cert, lits, g, ht, env, st, base, w)]
        exp_ok(e, cert, lits, g) && agree(cert, lits, g, ht, env, st, base, w)
        implies computes(none, st, Opd::Imm(k), eval(e, env, mode), n, w) by {
        lemma_same_refl(st, n, w);
    }
}

/// A temporary below `base` needs no code: it is the register of the same
/// number.
proof fn lemma_temp_code(t: Temp, base: Reg, n: Reg, mode: Mode)
    requires
        t < base,
        base <= n,
    ensures
        exp_code_ok(
            Exp::Temp(t),
            Seq::empty(),
            Opd::Reg(t),
            base,
            n,
            n,
            mode,
        ),
{
    let w = mode.width;
    let (e, none) = (Exp::Temp(t), Seq::<Instr>::empty());
    assert forall|cert: Cert, lits: nat, g: Seq<Ty>, ht: HeapTys, env: Env,
        st: LState|
        #![trigger agree(cert, lits, g, ht, env, st, base, w)]
        exp_ok(e, cert, lits, g) && agree(cert, lits, g, ht, env, st, base, w)
        implies computes(none, st, Opd::Reg(t), eval(e, env, mode), n, w) by {
        // { register t holds temporary t }
        assert(read_reg(st, t, w) == read_temp(env, t, w));
        lemma_same_refl(st, n, w);
    }
}

/// Code for `a op b`: the code for `a`, then for `b`, then for `op`.  The
/// code for `b` uses scratch registers above `a`'s result, so it keeps it,
/// and it keeps the registers below `base`, so the state still agrees with
/// the IR's when it starts.
proof fn lemma_bin_code(
    op: BinOp,
    a: Exp,
    b: Exp,
    ia: Seq<Instr>,
    ib: Seq<Instr>,
    iop: Seq<Instr>,
    oa: Opd,
    ob: Opd,
    o: Opd,
    base: Reg,
    n: Reg,
    n1: Reg,
    n2: Reg,
    n3: Reg,
    mode: Mode,
)
    requires
        exp_code_ok(a, ia, oa, base, n, n1, mode),
        exp_code_ok(b, ib, ob, base, n1, n2, mode),
        op_code_ok(op, iop, oa, ob, o, n2, n3, mode),
    ensures
        exp_code_ok(mk_bin(op, a, b), ia + ib + iop, o, base, n, n3, mode),
{
    let w = mode.width;
    let is = ia + ib + iop;
    let e = mk_bin(op, a, b);
    assert forall|cert: Cert, lits: nat, g: Seq<Ty>, ht: HeapTys, env: Env,
        st: LState|
        #![trigger agree(cert, lits, g, ht, env, st, base, w)]
        exp_ok(e, cert, lits, g) && agree(cert, lits, g, ht, env, st, base, w)
        implies computes(is, st, o, eval(e, env, mode), n, w) by {
        lemma_run_append(ia + ib, iop, st, w);
        lemma_run_append(ia, ib, st, w);
        // { exp_ok(a), exp_ok(b) }
        assert(computes(ia, st, oa, eval(a, env, mode), n, w));
        if let Ev::Val(x) = eval(a, env, mode) {
            let s1 = run(ia, st, w)->Ok_0;
            // { oa = x, same_below(st, ·, n) }: still agrees with env
            lemma_same_mono(st, s1, n, base, w);
            lemma_agree_same(cert, lits, g, ht, env, st, s1, base, w);
            assert(computes(ib, s1, ob, eval(b, env, mode), n1, w));
            if let Ev::Val(y) = eval(b, env, mode) {
                let s2 = run(ib, s1, w)->Ok_0;
                // { oa = x (it is below n1), ob = y, same_below(st, ·, n) }
                assert(opd_val(oa, s2, w) == x) by {
                    if let Opd::Reg(r) = oa {
                        assert(read_reg(s1, r, w) == read_reg(s2, r, w));
                    }
                }
                lemma_same_mono(s1, s2, n1, n, w);
                lemma_same_trans(st, s1, s2, n, w);
                assert(computes(iop, s2, o, eval_binop(op, x, y, mode), n2, w));
                if let Ev::Val(v) = eval_binop(op, x, y, mode) {
                    // { o = x op y }
                    let s3 = run(iop, s2, w)->Ok_0;
                    lemma_same_mono(s2, s3, n2, n, w);
                    lemma_same_trans(st, s2, s3, n, w);
                }
            }
        }
    }
}

// ===== the checks of an access ==========================================

/// The nil check: `z = icmp eq ptr po, null;  guard z: Nil`.
pub open spec fn nil_seq(po: POpd, z: Reg) -> Seq<Instr> {
    seq![
        Instr::PtrEq(z, po, POpd::Null),
        Instr::Guard(Opd::Reg(z), Fault::Nil),
    ]
}

/// `{ po = null }  nil_seq  { fault Nil }`  and
/// `{ po = x, x != null }  nil_seq  { po = x, same_below(st, ·, n) }`
proof fn lemma_nil_code(po: POpd, z: Reg, n: Reg, st: LState, w: Width) -> (st2:
    LState)
    requires
        popd_below(po, n),
        z >= n,
    ensures
        popd_val(po, st) is Null ==> run(nil_seq(po, z), st, w)
            == LRes::Fault(Fault::Nil, st.world),
        popd_val(po, st) is Ref ==> {
            &&& run(nil_seq(po, z), st, w) == LRes::Ok(st2)
            &&& popd_val(po, st2) == popd_val(po, st)
            &&& same_below(st, st2, n, w)
        },
{
    hide(wrap);
    let c = nil_seq(po, z);
    let x = popd_val(po, st);
    lemma_same_refl(st, n, w);
    lemma_from_ends(c, st, w);
    // { po = x }
    let s1 = rule_write(c, 0, z, bool_val(x == Ptr::Null), st, st, n, w);
    // { z = [x = null] }
    rule_guard(c, 1, Opd::Reg(z), Fault::Nil, s1, w);
    // null: fault Nil, as the IR does;  otherwise on, with po = x still
    lemma_from_ends(c, s1, w);
    if let POpd::Reg(r) = po {
        assert(read_preg(st, r) == read_preg(s1, r));
    }
    s1
}

/// The bounds check and the offset of element `oi` of the array `po`
/// points to, with registers from `d` up:
///
/// ```text
///   len = load iW po, 0        the array's length
///   lo  = icmp slt oi, 0       guard lo: Bounds
///   hi  = icmp sle len, oi     guard hi: Bounds
///   t   = mul oi, S
///   off = add t, S             (oi + 1) * S: the element's byte offset
/// ```
pub open spec fn bounds_seq(po: POpd, oi: Opd, d: Reg, w: Width) -> Seq<
    Instr,
> {
    let s = Opd::Imm(word_bytes(w) as i64);
    let (len, lo, hi, t, off) = (
        d,
        (d + 1) as Reg,
        (d + 2) as Reg,
        (d + 3) as Reg,
        (d + 4) as Reg,
    );
    seq![
        Instr::Load(len, po, Opd::Imm(0)),
        Instr::Cmp(Pred::Slt, lo, oi, Opd::Imm(0)),
        Instr::Guard(Opd::Reg(lo), Fault::Bounds),
        Instr::Cmp(Pred::Sle, hi, Opd::Reg(len), oi),
        Instr::Guard(Opd::Reg(hi), Fault::Bounds),
        Instr::Bin(Arith::Mul, t, oi, s),
        Instr::Bin(Arith::Add, off, Opd::Reg(t), s),
    ]
}

/// The length of an array that fits in the address space is an `iW`.
proof fn lemma_len_in_range(len: int, w: Width)
    requires
        0 <= len,
        (len + 1) * word_bytes(w) <= max_int(w),
    ensures
        in_range(len, w),
        in_range(word_bytes(w), w),
{
    let s = word_bytes(w);
    assert(len <= (len + 1) * s) by (nonlinear_arith)
        requires
            0 <= len,
            1 <= s,
    ;
}

/// The offsets of element `v` of such an array: `v * S` and `(v + 1) * S`
/// are `iW`s.
proof fn lemma_offsets(v: int, len: int, w: Width)
    requires
        0 <= v < len,
        (len + 1) * word_bytes(w) <= max_int(w),
    ensures
        in_range(v * word_bytes(w), w),
        v * word_bytes(w) + word_bytes(w) == (v + 1) * word_bytes(w),
        in_range((v + 1) * word_bytes(w), w),
{
    let s = word_bytes(w);
    assert(v * s + s == (v + 1) * s) by (nonlinear_arith);
    assert(0 <= v * s <= (v + 1) * s <= (len + 1) * s) by (nonlinear_arith)
        requires
            0 <= v < len,
            1 <= s,
    ;
}

/// `{ po = b, an array of len elements; oi = v }  bounds_seq  ...`:
/// a fault `Bounds` if `v` is outside the array, as the IR's check;
/// otherwise `off = (v + 1) * S`, with `po` and the registers below `n`
/// kept.
proof fn lemma_bounds_code(
    po: POpd,
    oi: Opd,
    d: Reg,
    n: Reg,
    b: nat,
    len: int,
    st: LState,
    w: Width,
) -> (st2: LState)
    requires
        popd_below(po, n),
        opd_below(oi, n),
        d >= n,
        d + 5 <= u32::MAX,
        popd_val(po, st) == Ptr::Ref(b),
        arr_at(st.heap, b, len, w),
    ensures
        ({
            let v = opd_val(oi, st, w);
            let c = bounds_seq(po, oi, d, w);
            &&& !(0 <= v < len) ==> run(c, st, w) == LRes::Fault(
                Fault::Bounds,
                st.world,
            )
            &&& 0 <= v < len ==> {
                &&& run(c, st, w) == LRes::Ok(st2)
                &&& opd_val(Opd::Reg((d + 4) as Reg), st2, w) == (v + 1)
                    * word_bytes(w)
                &&& popd_val(po, st2) == Ptr::Ref(b)
                &&& same_below(st, st2, n, w)
            }
        }),
{
    hide(wrap);
    let c = bounds_seq(po, oi, d, w);
    let s = word_bytes(w);
    let (lr, lo, hi, t, off) = (
        d,
        (d + 1) as Reg,
        (d + 2) as Reg,
        (d + 3) as Reg,
        (d + 4) as Reg,
    );
    let v = opd_val(oi, st, w);
    lemma_same_refl(st, n, w);
    lemma_from_ends(c, st, w);
    lemma_small_imms(st, w);
    lemma_len_in_range(len, w);
    lemma_wrap_id(len, w);
    lemma_wrap_id(s, w);
    assert((s as i64) as int == s);
    // { po = b, an array of len elements;  oi = v }
    lemma_word_at(st.heap, b, 0, w);
    let s1 = rule_write(c, 0, lr, len, st, st, n, w);
    // { lr = len }
    let s2 = rule_write(c, 1, lo, bool_val(v < 0), st, s1, n, w);
    // { lo = [v < 0] }
    rule_guard(c, 2, Opd::Reg(lo), Fault::Bounds, s2, w);
    if v < 0 {
        // fault Bounds, as the IR does
        return s2;
    }
    let s3 = rule_write(c, 3, hi, bool_val(len <= v), st, s2, n, w);
    // { hi = [len <= v] }
    rule_guard(c, 4, Opd::Reg(hi), Fault::Bounds, s3, w);
    if len <= v {
        // fault Bounds, as the IR does
        return s3;
    }
    // { 0 <= v < len }
    lemma_offsets(v, len, w);
    lemma_wrap_id(v * s, w);
    lemma_wrap_id((v + 1) * s, w);
    let s4 = rule_write(c, 5, t, v * s, st, s3, n, w);
    // { t = v * S }
    let s5 = rule_write(c, 6, off, (v + 1) * s, st, s4, n, w);
    // { off = (v + 1) * S },  po = b still
    lemma_from_ends(c, s5, w);
    if let POpd::Reg(r) = po {
        assert(read_preg(st, r) == read_preg(s5, r));
    }
    s5
}

// ===== addresses ========================================================

/// The code for field `k` of the record `p` points to, after the code for
/// `p`, up to the nil check, for one start state.
proof fn lemma_field_code_at(
    p: PExp,
    k: u32,
    ip: Seq<Instr>,
    po: POpd,
    z: Reg,
    off: i64,
    base: Reg,
    n: Reg,
    mode: Mode,
    cert: Cert,
    lits: nat,
    g: Seq<Ty>,
    ht: HeapTys,
    env: Env,
    st: LState,
)
    requires
        pexp_code_ok(p, ip, po, base, n, z, mode),
        off as int == k as int * word_bytes(mode.width),
        in_range(off as int, mode.width),
        addr_ty(Addr::Field(p, k), cert, lits, g) is Some,
        agree(cert, lits, g, ht, env, st, base, mode.width),
    ensures
        finds(
            ip + nil_seq(po, z),
            st,
            po,
            Opd::Imm(off),
            eval_addr(Addr::Field(p, k), env, mode),
            cert,
            ht,
            n,
            mode.width,
        ),
{
    let w = mode.width;
    let a = Addr::Field(p, k);
    let t = addr_ty(a, cert, lits, g)->Some_0;
    lemma_run_append(ip, nil_seq(po, z), st, w);
    // { p_ok(p) }
    assert(pcomputes(ip, st, po, peval(p, env, mode), n, w));
    if let PEv::Val(x) = peval(p, env, mode) {
        let s1 = run(ip, st, w)->Ok_0;
        // { po = x, same_below(st, ·, n) }
        let s2 = lemma_nil_code(po, z, z, s1, w);
        // null: fault Nil, as the IR does
        if let Ptr::Ref(b) = x {
            // { po = b, the heap as at the start }: field k of a record b,
            // which is word k of it, at byte offset k * S
            lemma_same_mono(s1, s2, z, n, w);
            lemma_same_trans(st, s1, s2, n, w);
            lemma_addr_has(a, t, cert, lits, g, ht, env, mode);
            let l = Loc { block: b, index: k as nat };
            lemma_lay_read(cert, ht, env.mem, st.heap, w, l);
            lemma_word_at(st.heap, b, k as int, w);
            lemma_wrap_id(off as int, w);
        }
    }
}

/// Field `k` of the record `p` points to: the code for `p`, then the nil
/// check.  The field's byte offset `k * S` is an immediate.
proof fn lemma_field_code(
    p: PExp,
    k: u32,
    ip: Seq<Instr>,
    po: POpd,
    z: Reg,
    off: i64,
    base: Reg,
    n: Reg,
    mode: Mode,
)
    requires
        pexp_code_ok(p, ip, po, base, n, z, mode),
        z < u32::MAX,
        off as int == k as int * word_bytes(mode.width),
        in_range(off as int, mode.width),
    ensures
        addr_code_ok(
            Addr::Field(p, k),
            ip + nil_seq(po, z),
            po,
            Opd::Imm(off),
            base,
            n,
            (z + 1) as Reg,
            mode,
        ),
{
    let w = mode.width;
    let a = Addr::Field(p, k);
    let is = ip + nil_seq(po, z);
    assert forall|cert: Cert, lits: nat, g: Seq<Ty>, ht: HeapTys, env: Env,
        st: LState|
        #![trigger agree(cert, lits, g, ht, env, st, base, w)]
        addr_ty(a, cert, lits, g) is Some && agree(
            cert,
            lits,
            g,
            ht,
            env,
            st,
            base,
            w,
        ) implies finds(
        is,
        st,
        po,
        Opd::Imm(off),
        eval_addr(a, env, mode),
        cert,
        ht,
        n,
        w,
    ) by {
        lemma_field_code_at(
            p, k, ip, po, z, off, base, n, mode, cert, lits, g, ht, env, st,
        );
    }
}

/// The checks of element `oi` of the array `po` points to, with registers
/// from `d` up: the nil check, then the bounds check and the offset, which
/// ends up in register `d + 5`.
pub open spec fn elem_seq(po: POpd, oi: Opd, d: Reg, w: Width) -> Seq<Instr> {
    nil_seq(po, d) + bounds_seq(po, oi, (d + 1) as Reg, w)
}

/// The code for element `i` of the array `p` points to, for one start
/// state: the code for `p`, for `i`, then the checks.  The faults come in
/// the IR's order: `p`'s, `i`'s, `Nil`, `Bounds`.
proof fn lemma_elem_code_at(
    p: PExp,
    i: Exp,
    ip: Seq<Instr>,
    ii: Seq<Instr>,
    po: POpd,
    oi: Opd,
    d: Reg,
    base: Reg,
    n: Reg,
    n1: Reg,
    mode: Mode,
    cert: Cert,
    lits: nat,
    g: Seq<Ty>,
    ht: HeapTys,
    env: Env,
    st: LState,
)
    requires
        pexp_code_ok(p, ip, po, base, n, n1, mode),
        exp_code_ok(i, ii, oi, base, n1, d, mode),
        d + 6 <= u32::MAX,
        addr_ty(Addr::Elem(p, i), cert, lits, g) is Some,
        agree(cert, lits, g, ht, env, st, base, mode.width),
    ensures
        finds(
            ip + ii + elem_seq(po, oi, d, mode.width),
            st,
            po,
            Opd::Reg((d + 5) as Reg),
            eval_addr(Addr::Elem(p, i), env, mode),
            cert,
            ht,
            n,
            mode.width,
        ),
{
    let w = mode.width;
    let tp = pty(p, cert, lits, g)->Some_0;
    let (cn, cb) = (nil_seq(po, d), bounds_seq(po, oi, (d + 1) as Reg, w));
    lemma_run_append(ip + ii, cn + cb, st, w);
    lemma_run_append(ip, ii, st, w);
    // { p_ok(p), exp_ok(i) }
    assert(pcomputes(ip, st, po, peval(p, env, mode), n, w));
    if let PEv::Val(x) = peval(p, env, mode) {
        let s1 = run(ip, st, w)->Ok_0;
        // { po = x, same_below(st, ·, n) }: still agrees with env
        lemma_same_mono(st, s1, n, base, w);
        lemma_agree_same(cert, lits, g, ht, env, st, s1, base, w);
        assert(computes(ii, s1, oi, eval(i, env, mode), n1, w));
        if let Ev::Val(v) = eval(i, env, mode) {
            let s2 = run(ii, s1, w)->Ok_0;
            // { po = x (it is below n1), oi = v }
            assert(popd_val(po, s2) == x) by {
                if let POpd::Reg(r) = po {
                    assert(read_preg(s1, r) == read_preg(s2, r));
                }
            }
            lemma_same_mono(s1, s2, n1, n, w);
            lemma_same_trans(st, s1, s2, n, w);
            lemma_run_append(cn, cb, s2, w);
            let s3 = lemma_nil_code(po, d, d, s2, w);
            // null: fault Nil, as the IR does
            if let Ptr::Ref(b) = x {
                // { po = b }: an array of p's type, of len elements, with
                // its length in word 0
                lemma_pty_has(p, tp, cert, lits, g, ht, env, mode);
                assert(env.mem.blocks.dom().contains(b));
                lemma_lay_len(cert, ht, env.mem, st.heap, w, b);
                let len = words_len(env.mem, b);
                assert(opd_val(oi, s3, w) == v) by {
                    if let Opd::Reg(r) = oi {
                        assert(read_reg(s2, r, w) == read_reg(s3, r, w));
                    }
                }
                let s4 = lemma_bounds_code(
                    po,
                    oi,
                    (d + 1) as Reg,
                    d,
                    b,
                    len,
                    s3,
                    w,
                );
                // outside the array: fault Bounds, as the IR does
                if 0 <= v < len {
                    // { off = (v + 1) * S }: word v + 1 of b, element v
                    lemma_same_mono(s2, s3, d, n, w);
                    lemma_same_mono(s3, s4, d, n, w);
                    lemma_same_trans(st, s2, s3, n, w);
                    lemma_same_trans(st, s3, s4, n, w);
                    lemma_word_at(st.heap, b, v + 1, w);
                }
            }
        }
    }
}

/// Element `i` of the array `p` points to: the code for `p`, for `i`, then
/// the checks and the offset.
proof fn lemma_elem_code(
    p: PExp,
    i: Exp,
    ip: Seq<Instr>,
    ii: Seq<Instr>,
    po: POpd,
    oi: Opd,
    d: Reg,
    base: Reg,
    n: Reg,
    n1: Reg,
    mode: Mode,
)
    requires
        pexp_code_ok(p, ip, po, base, n, n1, mode),
        exp_code_ok(i, ii, oi, base, n1, d, mode),
        d + 6 <= u32::MAX,
    ensures
        addr_code_ok(
            Addr::Elem(p, i),
            ip + ii + elem_seq(po, oi, d, mode.width),
            po,
            Opd::Reg((d + 5) as Reg),
            base,
            n,
            (d + 6) as Reg,
            mode,
        ),
{
    let w = mode.width;
    let a = Addr::Elem(p, i);
    let is = ip + ii + elem_seq(po, oi, d, w);
    let off = Opd::Reg((d + 5) as Reg);
    assert forall|cert: Cert, lits: nat, g: Seq<Ty>, ht: HeapTys, env: Env,
        st: LState|
        #![trigger agree(cert, lits, g, ht, env, st, base, w)]
        addr_ty(a, cert, lits, g) is Some && agree(
            cert,
            lits,
            g,
            ht,
            env,
            st,
            base,
            w,
        ) implies finds(
        is,
        st,
        po,
        off,
        eval_addr(a, env, mode),
        cert,
        ht,
        n,
        w,
    ) by {
        lemma_elem_code_at(
            p,
            i,
            ip,
            ii,
            po,
            oi,
            d,
            base,
            n,
            n1,
            mode,
            cert,
            lits,
            g,
            ht,
            env,
            st,
        );
    }
}

// ===== loads ============================================================

/// `load a` of an integer, for one start state: the code for `a`, then a
/// load of the word it finds, which holds what the IR reads at `a`.
proof fn lemma_load_code_at(
    a: Addr,
    ia: Seq<Instr>,
    po: POpd,
    off: Opd,
    d: Reg,
    base: Reg,
    n: Reg,
    mode: Mode,
    cert: Cert,
    lits: nat,
    g: Seq<Ty>,
    ht: HeapTys,
    env: Env,
    st: LState,
)
    requires
        addr_code_ok(a, ia, po, off, base, n, d, mode),
        exp_ok(Exp::Load(Box::new(a)), cert, lits, g),
        agree(cert, lits, g, ht, env, st, base, mode.width),
    ensures
        computes(
            ia + seq![Instr::Load(d, po, off)],
            st,
            Opd::Reg(d),
            eval(Exp::Load(Box::new(a)), env, mode),
            n,
            mode.width,
        ),
{
    hide(wrap);
    let w = mode.width;
    let ld = seq![Instr::Load(d, po, off)];
    lemma_run_append(ia, ld, st, w);
    // { addr_ty(a) = Int }
    assert(finds(ia, st, po, off, eval_addr(a, env, mode), cert, ht, n, w));
    if let LEv::Loc(l) = eval_addr(a, env, mode) {
        let s1 = run(ia, st, w)->Ok_0;
        // { po, off point to the word of l }, which holds what l holds, an
        // integer x
        lemma_addr_has(a, Ty::Int, cert, lits, g, ht, env, mode);
        lemma_lay_read(cert, ht, env.mem, st.heap, w, l);
        let x = as_int(read_loc(env.mem, l));
        lemma_wrap_in_range(x, w);
        lemma_from_ends(ld, s1, w);
        let s2 = rule_write(ld, 0, d, wrap(x, w), st, s1, n, w);
        // { d = x truncated to W bits }, as the IR reads it
        lemma_from_ends(ld, s2, w);
    }
}

/// `load a` of an integer: the code for `a`, then `load iW`.
proof fn lemma_load_code(
    a: Addr,
    ia: Seq<Instr>,
    po: POpd,
    off: Opd,
    d: Reg,
    base: Reg,
    n: Reg,
    mode: Mode,
)
    requires
        addr_code_ok(a, ia, po, off, base, n, d, mode),
        d < u32::MAX,
    ensures
        exp_code_ok(
            Exp::Load(Box::new(a)),
            ia + seq![Instr::Load(d, po, off)],
            Opd::Reg(d),
            base,
            n,
            (d + 1) as Reg,
            mode,
        ),
{
    let w = mode.width;
    let e = Exp::Load(Box::new(a));
    let is = ia + seq![Instr::Load(d, po, off)];
    assert forall|cert: Cert, lits: nat, g: Seq<Ty>, ht: HeapTys, env: Env,
        st: LState|
        #![trigger agree(cert, lits, g, ht, env, st, base, w)]
        exp_ok(e, cert, lits, g) && agree(cert, lits, g, ht, env, st, base, w)
        implies computes(is, st, Opd::Reg(d), eval(e, env, mode), n, w) by {
        lemma_load_code_at(
            a, ia, po, off, d, base, n, mode, cert, lits, g, ht, env, st,
        );
    }
}

/// `load a` of a pointer, for one start state: the code for `a`, then a
/// load of the word it finds, which holds a pointer of `a`'s type.
proof fn lemma_pload_code_at(
    a: Addr,
    ia: Seq<Instr>,
    po: POpd,
    off: Opd,
    d: Reg,
    base: Reg,
    n: Reg,
    mode: Mode,
    cert: Cert,
    lits: nat,
    g: Seq<Ty>,
    ht: HeapTys,
    env: Env,
    st: LState,
)
    requires
        addr_code_ok(a, ia, po, off, base, n, d, mode),
        p_ok(PExp::Load(Box::new(a)), cert, lits, g),
        agree(cert, lits, g, ht, env, st, base, mode.width),
    ensures
        pcomputes(
            ia + seq![Instr::PLoad(d, po, off)],
            st,
            POpd::Reg(d),
            peval(PExp::Load(Box::new(a)), env, mode),
            n,
            mode.width,
        ),
{
    let w = mode.width;
    let ld = seq![Instr::PLoad(d, po, off)];
    let t = addr_ty(a, cert, lits, g)->Some_0;
    lemma_run_append(ia, ld, st, w);
    // { addr_ty(a) = t, a pointer type }
    assert(finds(ia, st, po, off, eval_addr(a, env, mode), cert, ht, n, w));
    if let LEv::Loc(l) = eval_addr(a, env, mode) {
        let s1 = run(ia, st, w)->Ok_0;
        // { po, off point to the word of l }, which holds what l holds, a
        // pointer y
        lemma_addr_has(a, t, cert, lits, g, ht, env, mode);
        lemma_lay_read(cert, ht, env.mem, st.heap, w, l);
        let y = as_ptr(read_loc(env.mem, l));
        lemma_from_ends(ld, s1, w);
        let s2 = rule_pwrite(ld, 0, d, y, st, s1, n, w);
        // { d = y }, as the IR reads it
        lemma_from_ends(ld, s2, w);
    }
}

/// `load a` of a pointer: the code for `a`, then `load ptr`.
proof fn lemma_pload_code(
    a: Addr,
    ia: Seq<Instr>,
    po: POpd,
    off: Opd,
    d: Reg,
    base: Reg,
    n: Reg,
    mode: Mode,
)
    requires
        addr_code_ok(a, ia, po, off, base, n, d, mode),
        d < u32::MAX,
    ensures
        pexp_code_ok(
            PExp::Load(Box::new(a)),
            ia + seq![Instr::PLoad(d, po, off)],
            POpd::Reg(d),
            base,
            n,
            (d + 1) as Reg,
            mode,
        ),
{
    let w = mode.width;
    let p = PExp::Load(Box::new(a));
    let is = ia + seq![Instr::PLoad(d, po, off)];
    assert forall|cert: Cert, lits: nat, g: Seq<Ty>, ht: HeapTys, env: Env,
        st: LState|
        #![trigger agree(cert, lits, g, ht, env, st, base, w)]
        p_ok(p, cert, lits, g) && agree(cert, lits, g, ht, env, st, base, w)
        implies pcomputes(is, st, POpd::Reg(d), peval(p, env, mode), n, w) by {
        lemma_pload_code_at(
            a, ia, po, off, d, base, n, mode, cert, lits, g, ht, env, st,
        );
    }
}

// ===== pointer code =====================================================

/// The operand of a pointer expression that needs no code.
pub open spec fn pleaf(p: PExp) -> POpd {
    match p {
        PExp::Temp(x) => POpd::Reg(x),
        PExp::Str(k) => POpd::Str(k),
        _ => POpd::Null,
    }
}

/// `nil`, a pointer temporary below `base` and a string literal need no
/// code: they are `null`, the pointer register of the same number, and the
/// global constant of the literal.
proof fn lemma_pleaf_code(p: PExp, base: Reg, n: Reg, mode: Mode)
    requires
        pexp_below(p, base),
        !(p is Load),
        base <= n,
    ensures
        pexp_code_ok(p, Seq::empty(), pleaf(p), base, n, n, mode),
{
    let w = mode.width;
    let none = Seq::<Instr>::empty();
    assert forall|cert: Cert, lits: nat, g: Seq<Ty>, ht: HeapTys, env: Env,
        st: LState|
        #![trigger agree(cert, lits, g, ht, env, st, base, w)]
        p_ok(p, cert, lits, g) && agree(cert, lits, g, ht, env, st, base, w)
        implies pcomputes(none, st, pleaf(p), peval(p, env, mode), n, w) by {
        if let PExp::Temp(x) = p {
            // { pointer register x holds pointer temporary x }
            assert(read_preg(st, x) == read_ptr(env, x));
        }
        lemma_same_refl(st, n, w);
    }
}

/// Code for `p == q` on pointers: the code for `p`, then for `q`, then
/// `icmp eq ptr` into `d`.  As for `a op b`, the code for `q` keeps the
/// result of `p` and the registers below `base`.
proof fn lemma_ptr_eq_code(
    p: PExp,
    q: PExp,
    ip: Seq<Instr>,
    iq: Seq<Instr>,
    op: POpd,
    oq: POpd,
    d: Reg,
    base: Reg,
    n: Reg,
    n1: Reg,
    mode: Mode,
)
    requires
        pexp_code_ok(p, ip, op, base, n, n1, mode),
        pexp_code_ok(q, iq, oq, base, n1, d, mode),
        d < u32::MAX,
    ensures
        exp_code_ok(
            Exp::PtrEq(Box::new(p), Box::new(q)),
            ip + iq + seq![Instr::PtrEq(d, op, oq)],
            Opd::Reg(d),
            base,
            n,
            (d + 1) as Reg,
            mode,
        ),
{
    let w = mode.width;
    let cmp = seq![Instr::PtrEq(d, op, oq)];
    let is = ip + iq + cmp;
    let e = Exp::PtrEq(Box::new(p), Box::new(q));
    assert forall|cert: Cert, lits: nat, g: Seq<Ty>, ht: HeapTys, env: Env,
        st: LState|
        #![trigger agree(cert, lits, g, ht, env, st, base, w)]
        exp_ok(e, cert, lits, g) && agree(cert, lits, g, ht, env, st, base, w)
        implies computes(is, st, Opd::Reg(d), eval(e, env, mode), n, w) by {
        lemma_run_append(ip + iq, cmp, st, w);
        lemma_run_append(ip, iq, st, w);
        // { p_ok(p), p_ok(q) }
        assert(pcomputes(ip, st, op, peval(p, env, mode), n, w));
        if let PEv::Val(x) = peval(p, env, mode) {
            let s1 = run(ip, st, w)->Ok_0;
            // { op = x, same_below(st, ·, n) }: still agrees with env
            lemma_same_mono(st, s1, n, base, w);
            lemma_agree_same(cert, lits, g, ht, env, st, s1, base, w);
            assert(pcomputes(iq, s1, oq, peval(q, env, mode), n1, w));
            if let PEv::Val(y) = peval(q, env, mode) {
                let s2 = run(iq, s1, w)->Ok_0;
                // { op = x (it is below n1), oq = y, same_below(st, ·, n) }
                assert(popd_val(op, s2) == x) by {
                    if let POpd::Reg(r) = op {
                        assert(read_preg(s1, r) == read_preg(s2, r));
                    }
                }
                lemma_same_mono(s1, s2, n1, n, w);
                lemma_same_trans(st, s1, s2, n, w);
                lemma_from_ends(cmp, s2, w);
                let s3 = rule_write(cmp, 0, d, bool_val(x == y), st, s2, n, w);
                // { d = [x = y] }, as the IR compares
                lemma_from_ends(cmp, s3, w);
            }
        }
    }
}

// ===== the expression compiler ==========================================

pub struct ExpCode {
    pub instrs: Vec<Instr>,
    pub opd: Opd,
    /// First scratch register not used.
    pub next: Reg,
}

pub struct PExpCode {
    pub instrs: Vec<Instr>,
    pub opd: POpd,
    /// First scratch register not used.
    pub next: Reg,
}

pub struct AddrCode {
    pub instrs: Vec<Instr>,
    /// The pointer to the block.
    pub ptr: POpd,
    /// The byte offset of the word in the block.
    pub off: Opd,
    /// First scratch register not used.
    pub next: Reg,
}

/// Compile `a`, whose temporaries are below `base`, with scratch registers
/// from `n` up; `None` if registers run out, or if a field's byte offset is
/// not an `iW` (no record that fits in memory has such a field).
pub fn compile_addr(a: &Addr, base: Reg, n: Reg, mode: Mode) -> (r: Option<
    AddrCode,
>)
    requires
        addr_below(*a, base),
        base <= n,
    ensures
        r matches Some(c) ==> addr_code_ok(
            *a,
            c.instrs@,
            c.ptr,
            c.off,
            base,
            n,
            c.next,
            mode,
        ),
    decreases *a,
{
    match a {
        Addr::Field(p, k) => {
            let cp = compile_pexp(p, base, n, mode)?;
            let z = cp.next;
            if z == u32::MAX {
                return None;
            }
            let off: i64 = if word_size(mode.width) == 4 {
                (*k as i64) * 4
            } else {
                (*k as i64) * 8
            };
            if !fits(off, mode.width) {
                return None;
            }
            let ghost ip = cp.instrs@;
            let po = cp.opd;
            proof {
                lemma_field_code(*p, *k, ip, po, z, off, base, n, mode);
            }
            let mut is = cp.instrs;
            is.push(Instr::PtrEq(z, po, POpd::Null));
            is.push(Instr::Guard(Opd::Reg(z), Fault::Nil));
            proof {
                assert(is@ =~= ip + nil_seq(po, z));
            }
            let off = Opd::Imm(off);
            Some(AddrCode { instrs: is, ptr: po, off, next: z + 1 })
        },
        Addr::Elem(p, i) => {
            let cp = compile_pexp(p, base, n, mode)?;
            let ci = compile_exp(i, base, cp.next, mode)?;
            let d = ci.next;
            if d > u32::MAX - 6 {
                return None;
            }
            let (po, oi) = (cp.opd, ci.opd);
            let s = Opd::Imm(word_size(mode.width));
            let ghost (ip, ii) = (cp.instrs@, ci.instrs@);
            proof {
                let n1 = cp.next;
                lemma_elem_code(*p, *i, ip, ii, po, oi, d, base, n, n1, mode);
            }
            let mut is = cp.instrs;
            let mut ii2 = ci.instrs;
            is.append(&mut ii2);
            is.push(Instr::PtrEq(d, po, POpd::Null));
            is.push(Instr::Guard(Opd::Reg(d), Fault::Nil));
            is.push(Instr::Load(d + 1, po, Opd::Imm(0)));
            is.push(Instr::Cmp(Pred::Slt, d + 2, oi, Opd::Imm(0)));
            is.push(Instr::Guard(Opd::Reg(d + 2), Fault::Bounds));
            is.push(Instr::Cmp(Pred::Sle, d + 3, Opd::Reg(d + 1), oi));
            is.push(Instr::Guard(Opd::Reg(d + 3), Fault::Bounds));
            is.push(Instr::Bin(Arith::Mul, d + 4, oi, s));
            is.push(Instr::Bin(Arith::Add, d + 5, Opd::Reg(d + 4), s));
            proof {
                assert(is@ =~= ip + ii + elem_seq(po, oi, d, mode.width));
            }
            let off = Opd::Reg(d + 5);
            Some(AddrCode { instrs: is, ptr: po, off, next: d + 6 })
        },
    }
}

/// Compile `p`, whose temporaries are below `base`, with scratch registers
/// from `n` up; `None` if registers run out.
pub fn compile_pexp(p: &PExp, base: Reg, n: Reg, mode: Mode) -> (r: Option<
    PExpCode,
>)
    requires
        pexp_below(*p, base),
        base <= n,
    ensures
        r matches Some(c) ==> pexp_code_ok(
            *p,
            c.instrs@,
            c.opd,
            base,
            n,
            c.next,
            mode,
        ),
    decreases *p,
{
    if let PExp::Load(a) = p {
        let ca = compile_addr(a, base, n, mode)?;
        let d = ca.next;
        if d == u32::MAX {
            return None;
        }
        let ghost ia = ca.instrs@;
        let ld = Instr::PLoad(d, ca.ptr, ca.off);
        proof {
            lemma_pload_code(**a, ia, ca.ptr, ca.off, d, base, n, mode);
            assert(*p == PExp::Load(Box::new(**a)));
        }
        let mut is = ca.instrs;
        is.push(ld);
        proof {
            assert(is@ =~= ia + seq![ld]);
        }
        return Some(PExpCode { instrs: is, opd: POpd::Reg(d), next: d + 1 });
    }
    let opd = match p {
        PExp::Nil => POpd::Null,
        PExp::Temp(x) => POpd::Reg(*x),
        PExp::Str(k) => POpd::Str(*k),
        // not reached: handled above
        PExp::Load(_) => return None,
    };
    proof {
        lemma_pleaf_code(*p, base, n, mode);
    }
    Some(PExpCode { instrs: Vec::new(), opd, next: n })
}

/// Code for an operator on operands below `n`, with scratch registers
/// from `d >= n` up.
#[allow(unused_variables)]  // `n` appears only in the contract
fn op_code(op: BinOp, oa: Opd, ob: Opd, d: Reg, n: Reg, mode: Mode) -> (r:
    Option<(Vec<Instr>, Opd, Reg)>)
    requires
        opd_below(oa, n),
        opd_below(ob, n),
        d >= n,
    ensures
        r matches Some((is, o, n2)) ==> op_code_ok(
            op,
            is@,
            oa,
            ob,
            o,
            n,
            n2,
            mode,
        ),
{
    if d > u32::MAX - 8 {
        return None;
    }
    let mut is = Vec::new();
    let aop = match op {
        BinOp::Add => Some(Arith::Add),
        BinOp::Sub => Some(Arith::Sub),
        BinOp::Mul => Some(Arith::Mul),
        _ => None,
    };
    if let Some(aop) = aop {
        match mode.overflow {
            Overflow::Wrap => is.push(Instr::Bin(aop, d, oa, ob)),
            Overflow::Trap => {
                is.push(Instr::BinOvf(aop, d, d + 1, oa, ob));
                is.push(Instr::Guard(Opd::Reg(d + 1), Fault::Overflow));
            },
        }
        proof {
            assert(is@ =~= arith_seq(aop, oa, ob, d, mode));
            lemma_arith_code(op, aop, oa, ob, d, n, mode);
        }
        Some((is, Opd::Reg(d), d + 2))
    } else if matches!(op, BinOp::Div) {
        let (m, b1, q, ng) = (d + 1, d + 2, d + 3, d + 4);
        is.push(Instr::Cmp(Pred::Eq, d, ob, Opd::Imm(0)));
        is.push(Instr::Guard(Opd::Reg(d), Fault::DivByZero));
        is.push(Instr::Cmp(Pred::Eq, m, ob, Opd::Imm(-1)));
        is.push(Instr::Select(b1, Opd::Reg(m), Opd::Imm(1), ob));
        is.push(Instr::SDiv(q, oa, Opd::Reg(b1)));
        match mode.overflow {
            Overflow::Wrap => {
                is.push(Instr::Bin(Arith::Sub, ng, Opd::Imm(0), oa))
            },
            Overflow::Trap => {
                let (ov, bad) = (d + 5, d + 6);
                is.push(Instr::BinOvf(Arith::Sub, ng, ov, Opd::Imm(0), oa));
                let (rm, rov) = (Opd::Reg(m), Opd::Reg(ov));
                is.push(Instr::Select(bad, rm, rov, Opd::Imm(0)));
                is.push(Instr::Guard(Opd::Reg(bad), Fault::Overflow));
            },
        }
        is.push(Instr::Select(d + 7, Opd::Reg(m), Opd::Reg(ng), Opd::Reg(q)));
        proof {
            assert(is@ =~= div_seq(oa, ob, d, mode));
            lemma_div_code(oa, ob, d, n, mode);
        }
        Some((is, Opd::Reg(d + 7), d + 8))
    } else {
        let p = match op {
            BinOp::Lt => Pred::Slt,
            BinOp::Le => Pred::Sle,
            BinOp::Eq => Pred::Eq,
            _ => Pred::Ne,
        };
        is.push(Instr::Cmp(p, d, oa, ob));
        proof {
            assert(is@ =~= seq![Instr::Cmp(p, d, oa, ob)]);
            lemma_cmp_code(op, p, oa, ob, d, n, mode);
        }
        Some((is, Opd::Reg(d), d + 1))
    }
}

/// Compile `e`, whose temporaries are below `base`, with scratch registers
/// from `n` up; `None` if registers run out.
pub fn compile_exp(e: &Exp, base: Reg, n: Reg, mode: Mode) -> (r: Option<
    ExpCode,
>)
    requires
        exp_below(*e, base),
        base <= n,
    ensures
        r matches Some(c) ==> exp_code_ok(
            *e,
            c.instrs@,
            c.opd,
            base,
            n,
            c.next,
            mode,
        ),
    decreases *e,
{
    match e {
        Exp::Const(k) => {
            proof {
                lemma_const_code(*k, base, n, mode);
            }
            Some(ExpCode { instrs: Vec::new(), opd: Opd::Imm(*k), next: n })
        },
        Exp::Temp(t) => {
            proof {
                lemma_temp_code(*t, base, n, mode);
            }
            Some(ExpCode { instrs: Vec::new(), opd: Opd::Reg(*t), next: n })
        },
        Exp::BinOp(op, a, b) => {
            let ca = compile_exp(a, base, n, mode)?;
            let cb = compile_exp(b, base, ca.next, mode)?;
            let (iop, o, n3) = op_code(
                *op,
                ca.opd,
                cb.opd,
                cb.next,
                cb.next,
                mode,
            )?;
            proof {
                lemma_bin_code(
                    *op,
                    **a,
                    **b,
                    ca.instrs@,
                    cb.instrs@,
                    iop@,
                    ca.opd,
                    cb.opd,
                    o,
                    base,
                    n,
                    ca.next,
                    cb.next,
                    n3,
                    mode,
                );
                assert(*e == mk_bin(*op, **a, **b));
            }
            let ghost all = ca.instrs@ + cb.instrs@ + iop@;
            let mut is = ca.instrs;
            let mut ib = cb.instrs;
            let mut iop = iop;
            is.append(&mut ib);
            is.append(&mut iop);
            proof {
                assert(is@ =~= all);
            }
            Some(ExpCode { instrs: is, opd: o, next: n3 })
        },
        Exp::PtrEq(p, q) => {
            let cp = compile_pexp(p, base, n, mode)?;
            let cq = compile_pexp(q, base, cp.next, mode)?;
            let d = cq.next;
            if d == u32::MAX {
                return None;
            }
            let ghost (ip, iq) = (cp.instrs@, cq.instrs@);
            let cmp = Instr::PtrEq(d, cp.opd, cq.opd);
            proof {
                lemma_ptr_eq_code(
                    **p,
                    **q,
                    ip,
                    iq,
                    cp.opd,
                    cq.opd,
                    d,
                    base,
                    n,
                    cp.next,
                    mode,
                );
                assert(*e == Exp::PtrEq(Box::new(**p), Box::new(**q)));
            }
            let mut is = cp.instrs;
            let mut iq2 = cq.instrs;
            is.append(&mut iq2);
            is.push(cmp);
            proof {
                assert(is@ =~= ip + iq + seq![cmp]);
            }
            Some(ExpCode { instrs: is, opd: Opd::Reg(d), next: d + 1 })
        },
        Exp::Load(a) => {
            let ca = compile_addr(a, base, n, mode)?;
            let d = ca.next;
            if d == u32::MAX {
                return None;
            }
            let ghost ia = ca.instrs@;
            let ld = Instr::Load(d, ca.ptr, ca.off);
            proof {
                lemma_load_code(**a, ia, ca.ptr, ca.off, d, base, n, mode);
                assert(*e == Exp::Load(Box::new(**a)));
            }
            let mut is = ca.instrs;
            is.push(ld);
            proof {
                assert(is@ =~= ia + seq![ld]);
            }
            Some(ExpCode { instrs: is, opd: Opd::Reg(d), next: d + 1 })
        },
    }
}

// ===== argument lists ===================================================

/// The operand `a` is below `n`.
pub open spec fn larg_below(a: LArg, n: Reg) -> bool {
    match a {
        LArg::Int(o) => opd_below(o, n),
        LArg::Ptr(p) => popd_below(p, n),
    }
}

pub open spec fn largs_below(os: Seq<LArg>, n: Reg) -> bool {
    forall|k: int| 0 <= k < os.len() ==> #[trigger] larg_below(os[k], n)
}

/// Argument `x` is well-typed.
pub open spec fn arg_ok(x: Arg, c: Cert, n: nat, g: Seq<Ty>) -> bool {
    match x {
        Arg::Int(e) => exp_ok(e, c, n, g),
        Arg::Ptr(p) => p_ok(p, c, n, g),
    }
}

/// Every argument of `a` is well-typed.
pub open spec fn args_ok(a: Args, c: Cert, n: nat, g: Seq<Ty>) -> bool
    decreases a,
{
    match a {
        Args::Nil => true,
        Args::Cons(x, r) => arg_ok(x, c, n, g) && args_ok(*r, c, n, g),
    }
}

/// The Hoare triple of code that computes arguments, for one start state
/// `st`:
///
/// - if `r` is the values `vs`:  `{ st } is { os = vs, same_below(st, ·, n) }`
/// - if `r` is a fault `f`:      `{ st } is { fault f }`, in `st`'s world
pub open spec fn args_run(
    is: Seq<Instr>,
    st: LState,
    os: Seq<LArg>,
    r: Evs,
    n: Reg,
    w: Width,
) -> bool {
    match r {
        Evs::Vals(vs) => {
            &&& run(is, st, w) is Ok
            &&& larg_vals(os, run(is, st, w)->Ok_0, w) == vs
            &&& same_below(st, run(is, st, w)->Ok_0, n, w)
        },
        Evs::Err(f) => run(is, st, w) == LRes::Fault(f, st.world),
    }
}

/// From every machine state that agrees below `base` with a state of the
/// IR in which the arguments `a` are well-typed, `is` computes them, left
/// to right, into the operands `os` and keeps the registers below `n`.
pub open spec fn args_computes(
    a: Args,
    is: Seq<Instr>,
    os: Seq<LArg>,
    base: Reg,
    n: Reg,
    mode: Mode,
) -> bool {
    let w = mode.width;
    forall|cert: Cert, lits: nat, g: Seq<Ty>, ht: HeapTys, env: Env,
        st: LState|
        #![trigger agree(cert, lits, g, ht, env, st, base, w)]
        args_ok(a, cert, lits, g) && agree(cert, lits, g, ht, env, st, base, w)
            ==> args_run(is, st, os, eval_args(a, env, mode), n, w)
}

/// `is` computes the arguments `a` into the operands `os`, one each, of
/// the arguments' sorts (`args_computes`); the temporaries of `a` are below
/// `base`, and the scratch registers from `n` up to `n2`.
pub open spec fn args_code_ok(
    a: Args,
    is: Seq<Instr>,
    os: Seq<LArg>,
    base: Reg,
    n: Reg,
    n2: Reg,
    mode: Mode,
) -> bool {
    &&& base <= n <= n2
    &&& largs_below(os, n2)
    &&& larg_sorts(os) == arg_sorts(a)
    &&& args_computes(a, is, os, base, n, mode)
}

/// `is` computes argument `x` into the operand `o` of its sort.
pub open spec fn arg_code_ok(
    x: Arg,
    is: Seq<Instr>,
    o: LArg,
    base: Reg,
    n: Reg,
    n2: Reg,
    mode: Mode,
) -> bool {
    match (x, o) {
        (Arg::Int(e), LArg::Int(oe)) => {
            exp_code_ok(e, is, oe, base, n, n2, mode)
        },
        (Arg::Ptr(p), LArg::Ptr(op)) => {
            pexp_code_ok(p, is, op, base, n, n2, mode)
        },
        _ => false,
    }
}

/// No arguments need no code.
pub proof fn lemma_nil_args_code(base: Reg, n: Reg, mode: Mode)
    requires
        base <= n,
    ensures
        args_code_ok(Args::Nil, Seq::empty(), Seq::empty(), base, n, n, mode),
{
    let w = mode.width;
    let none = Seq::<Instr>::empty();
    reveal(eval_args);
    assert(larg_sorts(Seq::empty()) =~= arg_sorts(Args::Nil));
    assert forall|cert: Cert, lits: nat, g: Seq<Ty>, ht: HeapTys, env: Env,
        st: LState|
        #![trigger agree(cert, lits, g, ht, env, st, base, w)]
        args_ok(Args::Nil, cert, lits, g) && agree(
            cert,
            lits,
            g,
            ht,
            env,
            st,
            base,
            w,
        ) implies args_run(
        none,
        st,
        Seq::empty(),
        eval_args(Args::Nil, env, mode),
        n,
        w,
    ) by {
        assert(larg_vals(Seq::empty(), st, w) =~= Seq::<Val>::empty());
        lemma_same_refl(st, n, w);
    }
}

/// The code for `x, r`, for one start state: the code for `x`, then for
/// the rest, which keeps `x`'s operand, as for `a op b`.
proof fn lemma_cons_args_at(
    x: Arg,
    r: Args,
    ix: Seq<Instr>,
    ir: Seq<Instr>,
    o: LArg,
    os: Seq<LArg>,
    base: Reg,
    n: Reg,
    n1: Reg,
    n2: Reg,
    mode: Mode,
    cert: Cert,
    lits: nat,
    g: Seq<Ty>,
    ht: HeapTys,
    env: Env,
    st: LState,
)
    requires
        arg_code_ok(x, ix, o, base, n, n1, mode),
        args_code_ok(r, ir, os, base, n1, n2, mode),
        args_ok(Args::Cons(x, Box::new(r)), cert, lits, g),
        agree(cert, lits, g, ht, env, st, base, mode.width),
    ensures
        args_run(
            ix + ir,
            st,
            seq![o] + os,
            eval_args(Args::Cons(x, Box::new(r)), env, mode),
            n,
            mode.width,
        ),
{
    let w = mode.width;
    reveal(eval_args);
    lemma_run_append(ix, ir, st, w);
    // { arg_ok(x) }: the code for x computes it
    match x {
        Arg::Int(e) => {
            assert(computes(ix, st, o->Int_0, eval(e, env, mode), n, w));
        },
        Arg::Ptr(p) => {
            assert(pcomputes(ix, st, o->Ptr_0, peval(p, env, mode), n, w));
        },
    }
    if let VEv::Val(v) = eval_arg(x, env, mode) {
        let s1 = run(ix, st, w)->Ok_0;
        // { o = v, same_below(st, ·, n) }: still agrees with env
        lemma_same_mono(st, s1, n, base, w);
        lemma_agree_same(cert, lits, g, ht, env, st, s1, base, w);
        assert(args_run(ir, s1, os, eval_args(r, env, mode), n1, w));
        if let Evs::Vals(vs) = eval_args(r, env, mode) {
            let s2 = run(ir, s1, w)->Ok_0;
            // { o = v (it is below n1), os = vs, same_below(st, ·, n) }
            assert(larg_val(o, s2, w) == v) by {
                match o {
                    LArg::Int(Opd::Reg(q)) => {
                        assert(read_reg(s1, q, w) == read_reg(s2, q, w));
                    },
                    LArg::Ptr(POpd::Reg(q)) => {
                        assert(read_preg(s1, q) == read_preg(s2, q));
                    },
                    _ => {},
                }
            }
            assert(larg_vals(seq![o] + os, s2, w) =~= seq![v] + vs);
            lemma_same_mono(s1, s2, n1, n, w);
            lemma_same_trans(st, s1, s2, n, w);
        }
    }
}

/// The code for `x, r`: the code for `x`, then for the rest.
pub proof fn lemma_cons_args_code(
    x: Arg,
    r: Args,
    ix: Seq<Instr>,
    ir: Seq<Instr>,
    o: LArg,
    os: Seq<LArg>,
    base: Reg,
    n: Reg,
    n1: Reg,
    n2: Reg,
    mode: Mode,
)
    requires
        arg_code_ok(x, ix, o, base, n, n1, mode),
        args_code_ok(r, ir, os, base, n1, n2, mode),
    ensures
        args_code_ok(
            Args::Cons(x, Box::new(r)),
            ix + ir,
            seq![o] + os,
            base,
            n,
            n2,
            mode,
        ),
{
    let w = mode.width;
    let a = Args::Cons(x, Box::new(r));
    let (is, all) = (ix + ir, seq![o] + os);
    assert(larg_sorts(all) =~= arg_sorts(a));
    assert forall|k: int| 0 <= k < all.len() implies #[trigger] larg_below(
        all[k],
        n2,
    ) by {
        if k > 0 {
            assert(all[k] == os[k - 1]);
        }
    }
    assert forall|cert: Cert, lits: nat, g: Seq<Ty>, ht: HeapTys, env: Env,
        st: LState|
        #![trigger agree(cert, lits, g, ht, env, st, base, w)]
        args_ok(a, cert, lits, g) && agree(cert, lits, g, ht, env, st, base, w)
        implies args_run(is, st, all, eval_args(a, env, mode), n, w) by {
        lemma_cons_args_at(
            x, r, ix, ir, o, os, base, n, n1, n2, mode, cert, lits, g, ht, env,
            st,
        );
    }
}

pub struct ArgsCode {
    pub instrs: Vec<Instr>,
    /// The operands that hold the arguments' values.
    pub opds: Vec<LArg>,
    /// First scratch register not used.
    pub next: Reg,
}

/// Compile the arguments `a`, whose temporaries are below `base`, left to
/// right, with scratch registers from `n` up; `None` if registers run out.
pub fn compile_args(a: &Args, base: Reg, n: Reg, mode: Mode) -> (r: Option<
    ArgsCode,
>)
    requires
        args_below(*a, base),
        base <= n,
    ensures
        r matches Some(c) ==> args_code_ok(
            *a,
            c.instrs@,
            c.opds@,
            base,
            n,
            c.next,
            mode,
        ),
    decreases *a,
{
    match a {
        Args::Nil => {
            proof {
                lemma_nil_args_code(base, n, mode);
            }
            let (instrs, opds) = (Vec::new(), Vec::new());
            proof {
                assert(instrs@ =~= Seq::<Instr>::empty());
                assert(opds@ =~= Seq::<LArg>::empty());
            }
            Some(ArgsCode { instrs, opds, next: n })
        },
        Args::Cons(x, r) => {
            let (ix, o, n1) = match x {
                Arg::Int(e) => {
                    let ce = compile_exp(e, base, n, mode)?;
                    (ce.instrs, LArg::Int(ce.opd), ce.next)
                },
                Arg::Ptr(p) => {
                    let cp = compile_pexp(p, base, n, mode)?;
                    (cp.instrs, LArg::Ptr(cp.opd), cp.next)
                },
            };
            proof {
                assert(arg_code_ok(*x, ix@, o, base, n, n1, mode));
            }
            let cr = compile_args(r, base, n1, mode)?;
            proof {
                lemma_cons_args_code(
                    *x,
                    **r,
                    ix@,
                    cr.instrs@,
                    o,
                    cr.opds@,
                    base,
                    n,
                    n1,
                    cr.next,
                    mode,
                );
                assert(*a == Args::Cons(*x, Box::new(**r)));
            }
            let ghost (is_all, os_all) = (ix@ + cr.instrs@, seq![o] + cr.opds@);
            let mut is = ix;
            let mut ir = cr.instrs;
            is.append(&mut ir);
            let mut os = Vec::new();
            os.push(o);
            let mut or = cr.opds;
            os.append(&mut or);
            proof {
                assert(is@ =~= is_all);
                assert(os@ =~= os_all);
            }
            Some(ArgsCode { instrs: is, opds: os, next: cr.next })
        },
    }
}

// ===== runtime calls ====================================================

/// The function code generation calls for runtime function `f`: the same
/// one for `Sys` and `Lib`, `init_array` or `init_array_ptr` for an array.
/// A record is not one call: it is expanded into `alloc_record` and stores.
pub open spec fn lrt_of(f: Rt) -> Option<LRt> {
    match f {
        Rt::Sys(g) => Some(LRt::Sys(g)),
        Rt::Lib(g) => Some(LRt::Lib(g)),
        Rt::Alloc(Alloc::Array) => Some(LRt::InitArray),
        Rt::Alloc(Alloc::ArrayPtr) => Some(LRt::InitArrayPtr),
        Rt::Alloc(Alloc::Record) => None,
    }
}

/// The register a call's result goes to: that of the temporary.
pub open spec fn ldst_of(d: Option<Dst>) -> Option<LDst> {
    match d {
        Some(Dst::Int(t)) => Some(LDst::Int(t)),
        Some(Dst::Ptr(x)) => Some(LDst::Ptr(x)),
        None => None,
    }
}

pub fn ldst_of_exec(d: Option<Dst>) -> (r: Option<LDst>)
    ensures
        r == ldst_of(d),
{
    match d {
        Some(Dst::Int(t)) => Some(LDst::Int(t)),
        Some(Dst::Ptr(x)) => Some(LDst::Ptr(x)),
        None => None,
    }
}

/// The register a parameter is bound to: that of the temporary.
pub open spec fn lparam(d: Dst) -> LDst {
    match d {
        Dst::Int(t) => LDst::Int(t),
        Dst::Ptr(x) => LDst::Ptr(x),
    }
}

pub open spec fn lparams(ps: Seq<Dst>) -> Seq<LDst> {
    ps.map_values(|d: Dst| lparam(d))
}

pub fn lparams_of(ps: &[Dst]) -> (r: Vec<LDst>)
    ensures
        r@ == lparams(ps@),
{
    let mut r: Vec<LDst> = Vec::new();
    let mut i: usize = 0;
    while i < ps.len()
        invariant
            i <= ps.len(),
            r@.len() == i,
            forall|j: int| 0 <= j < i ==> r@[j] == lparam(ps@[j]),
        decreases ps.len() - i,
    {
        let p = match ps[i] {
            Dst::Int(t) => LDst::Int(t),
            Dst::Ptr(x) => LDst::Ptr(x),
        };
        r.push(p);
        i += 1;
    }
    proof {
        assert(r@ =~= lparams(ps@));
    }
    r
}

/// The parameters' temporaries are below `n`.
pub open spec fn params_below(ps: Seq<Dst>, n: Reg) -> bool {
    forall|i: int| 0 <= i < ps.len() ==> #[trigger] dst_below(Some(ps[i]), n)
}

/// A register bound for the parameters' temporaries.
pub fn params_bound(ps: &[Dst]) -> (r: Option<Reg>)
    ensures
        r matches Some(n) ==> params_below(ps@, n),
{
    let mut n: Reg = 0;
    let mut i: usize = 0;
    while i < ps.len()
        invariant
            i <= ps.len(),
            forall|j: int| 0 <= j < i ==> #[trigger] dst_below(Some(ps@[j]), n),
        decreases ps.len() - i,
    {
        let t = match ps[i] {
            Dst::Int(t) => t,
            Dst::Ptr(x) => x,
        };
        if t == u32::MAX {
            return None;
        }
        let ghost n0 = n;
        n = max_reg(n, t + 1);
        proof {
            // { the earlier ones below n0 <= n, this one below t + 1 <= n }
            assert forall|j: int| 0 <= j <= i implies #[trigger] dst_below(
                Some(ps@[j]),
                n,
            ) by {
                if j < i {
                    assert(dst_below(Some(ps@[j]), n0));
                }
            }
        }
        i += 1;
    }
    Some(n)
}

/// The sort of the values of type `t`.
pub open spec fn ty_sort(t: Ty) -> Sort {
    if t is Int {
        Sort::Int
    } else {
        Sort::Ptr
    }
}

pub open spec fn ty_sorts(ts: Seq<Ty>) -> Seq<Sort> {
    ts.map_values(|t: Ty| ty_sort(t))
}

/// Arguments of the types `ts` are well-typed, and of their sorts.
pub proof fn lemma_args_ok(a: Args, ts: Seq<Ty>, c: Cert, n: nat, g: Seq<Ty>)
    requires
        args_have(a, ts, c, n, g),
    ensures
        args_ok(a, c, n, g),
        arg_sorts(a) == ty_sorts(ts),
    decreases a,
{
    match a {
        Args::Nil => {
            assert(arg_sorts(a) =~= ty_sorts(ts));
        },
        Args::Cons(x, r) => {
            // { x has type ts[0]: an integer, or a pointer of a pointer type }
            assert(ty_sorts(ts).drop_first() =~= ty_sorts(ts.drop_first()));
            lemma_args_ok(*r, ts.drop_first(), c, n, g);
            assert(arg_sorts(a) =~= ty_sorts(ts));
        },
    }
}

/// Arguments of the types `str_tys(ss)`, those of a `Sys` or `Lib`
/// function, are well-typed, and of the sorts `ss`.
proof fn lemma_str_args_ok(a: Args, ss: Seq<Sort>, c: Cert, n: nat, g: Seq<Ty>)
    requires
        args_have(a, str_tys(ss), c, n, g),
    ensures
        args_ok(a, c, n, g),
        arg_sorts(a) == ss,
{
    lemma_args_ok(a, str_tys(ss), c, n, g);
    assert(ty_sorts(str_tys(ss)) =~= ss);
}

/// Argument `k` of values of the types `str_tys(ss)`, read as a pointer,
/// is `nil` or a string.
proof fn lemma_ptr_arg_str(ht: HeapTys, vs: Seq<Val>, ss: Seq<Sort>, k: int)
    requires
        vals_have(ht, vs, str_tys(ss)),
    ensures
        ptr_arg(vs, k) is Null || val_has(
            ht,
            Val::Ptr(ptr_arg(vs, k)),
            Ty::Str,
        ),
{
    if 0 <= k < vs.len() {
        assert(val_has(ht, vs[k], str_tys(ss)[k]));
    }
}

/// `call` of the `Sys` or `Lib` function `f`, on operands that hold the
/// values `vs` of its parameters' types, from a machine state that agrees
/// with the IR's: it ends as the IR's call does.
///
/// The runtime reads the same strings in the heap, so it returns the same
/// result, faults or exits the same way, and leaves the same new string,
/// if any; then the states agree for the heap typing extended with it.  Or
/// there is no room for the string, and the program ends with the events of
/// the IR's call.
proof fn lemma_call_at(
    d: Option<Dst>,
    f: Rt,
    lf: LRt,
    ov: Vec<LArg>,
    vs: Seq<Val>,
    base: Reg,
    mode: Mode,
    cert: Cert,
    lits: nat,
    g: Seq<Ty>,
    ht: HeapTys,
    env: Env,
    st: LState,
)
    requires
        !(f is Alloc),
        lrt_of(f) == Some(lf),
        dst_has(d, rt_res_ty(f), g),
        vals_have(ht, vs, str_tys(rt_params(f))),
        larg_sorts(ov@) == rt_params(f),
        larg_vals(ov@, st, mode.width) == vs,
        agree(cert, lits, g, ht, env, st, base, mode.width),
    ensures
        ends_as(
            rt_exec(f, d, vs, env, mode.width),
            step(Instr::Call(ldst_of(d), lf, ov), st, mode.width),
            cert,
            lits,
            g,
            ht,
            base,
            mode.width,
        ),
{
    let w = mode.width;
    let (m, h) = (env.mem, st.heap);
    reveal(call_step);
    // { the strings the runtime reads are the same in the heap }
    let ss = rt_params(f);
    lemma_ptr_arg_str(ht, vs, ss, 0);
    lemma_ptr_arg_str(ht, vs, ss, 1);
    lemma_str_same(cert, ht, m, h, w, ptr_arg(vs, 0));
    lemma_str_same(cert, ht, m, h, w, ptr_arg(vs, 1));
    // so it does on the heap what it does on the IR's memory
    lemma_lib_same(f, vs, m, h, env.world, w);
    let ht2 = lemma_lib_has(f, d, vs, env, mode, cert, lits, g, ht);
    if let RtRes::Ret(r, m2, w2) = rt_call(f, vs, m, env.world, w) {
        let h2 = heap_after(m, m2, h);
        let sz = new_bytes(h, h2, w);
        let env2 = after(env, m2, w2);
        lemma_give(env2, d, r);
        if sz <= st.room {
            // { the heap lays out the IR's memory, the new string too }
            if m2.next > m.next {
                lemma_rel_alloc(cert, ht, m, h, w, m2.blocks[m.next], Ty::Str);
            }
            let s2 = after_call(st, h2, w2, (st.room - sz) as nat);
            lemma_agree_after(
                cert,
                lits,
                g,
                ht,
                ht2,
                env,
                st,
                m2,
                h2,
                w2,
                (st.room - sz) as nat,
                base,
                w,
            );
            // { agree(env2, s2) for ht2 };  then the result to d
            match d {
                Some(Dst::Int(t)) => {
                    let v = r->Some_0->Int_0;
                    lemma_agree_set(
                        cert,
                        lits,
                        g,
                        ht2,
                        env2,
                        s2,
                        t,
                        v,
                        base,
                        w,
                    );
                    let (e3, s3) = (set_temp(env2, t, v), set_reg(s2, t, v));
                    assert(agree(cert, lits, g, ht2, e3, s3, base, w));
                },
                Some(Dst::Ptr(x)) => {
                    let p = r->Some_0->Ptr_0;
                    lemma_agree_set_ptr(
                        cert,
                        lits,
                        g,
                        ht2,
                        env2,
                        s2,
                        x,
                        p,
                        base,
                        w,
                    );
                    let (e3, s3) = (set_ptr(env2, x, p), set_preg(s2, x, p));
                    assert(agree(cert, lits, g, ht2, e3, s3, base, w));
                },
                None => {
                    assert(agree(cert, lits, g, ht2, env2, s2, base, w));
                },
            }
        }
        // otherwise out of memory, with the world the IR's call leaves
    }
}

/// `call` of `init_array` or `init_array_ptr` on operands that hold the
/// values `vs` of the length and the initial value, from a machine state
/// that agrees with the IR's: it ends as the IR's call does.  The runtime
/// makes the array as the heap lays it out, its length first, at the block
/// the IR makes it at; then the states agree for the heap typing extended
/// with it.  Or there is no room for it, and the program ends with the
/// events of the IR's call.
proof fn lemma_array_call_at(
    d: Option<Dst>,
    k: Alloc,
    lf: LRt,
    a: Args,
    ov: Vec<LArg>,
    vs: Seq<Val>,
    base: Reg,
    mode: Mode,
    cert: Cert,
    lits: nat,
    g: Seq<Ty>,
    ht: HeapTys,
    env: Env,
    st: LState,
)
    requires
        lrt_of(Rt::Alloc(k)) == Some(lf),
        rt_ok(Rt::Alloc(k), d, a, cert, lits, g),
        eval_args(a, env, mode) == Evs::Vals(vs),
        larg_sorts(ov@) == lrt_params(lf),
        larg_vals(ov@, st, mode.width) == vs,
        agree(cert, lits, g, ht, env, st, base, mode.width),
    ensures
        ends_as(
            rt_exec(Rt::Alloc(k), d, vs, env, mode.width),
            step(Instr::Call(ldst_of(d), lf, ov), st, mode.width),
            cert,
            lits,
            g,
            ht,
            base,
            mode.width,
        ),
{
    let w = mode.width;
    let (m, h) = (env.mem, st.heap);
    let (x, t) = (d->Some_0->Ptr_0, alloc_ty(d, g));
    reveal(call_step);
    reveal(rt_call);
    let ht2 = lemma_alloc_call_has(k, d, a, vs, env, mode, cert, lits, g, ht);
    let n = int_arg(vs, 0);
    // a negative length: NegativeSize on both sides, in the same world
    if n >= 0 {
        // { the IR makes n copies of v at next; the heap has the length
        //   first, as the layout of an array of type t }
        let v = match k {
            Alloc::ArrayPtr => Val::Ptr(ptr_arg(vs, 1)),
            _ => Val::Int(int_arg(vs, 1)),
        };
        let o = alloc_obj(k, vs);
        assert(lay_out(cert, t, o) == array_words(n, v));
        let h2 = alloc(h, array_words(n, v));
        let sz = obj_bytes(array_words(n, v), w);
        let m2 = alloc(m, o);
        let env2 = after(env, m2, env.world);
        let p = Ptr::Ref(m.next);
        lemma_give(env2, d, Some(Val::Ptr(p)));
        if sz <= st.room {
            // { (n + 1) * S <= room <= max_int: the array fits }
            lemma_rel_alloc(cert, ht, m, h, w, o, t);
            let room2 = (st.room - sz) as nat;
            lemma_agree_after(
                cert,
                lits,
                g,
                ht,
                ht2,
                env,
                st,
                m2,
                h2,
                env.world,
                room2,
                base,
                w,
            );
            // { agree(env2, s2) for ht2 };  then x := the new array
            let s2 = after_call(st, h2, st.world, room2);
            lemma_agree_set_ptr(cert, lits, g, ht2, env2, s2, x, p, base, w);
            let (e3, s3) = (set_ptr(env2, x, p), set_preg(s2, x, p));
            assert(agree(cert, lits, g, ht2, e3, s3, base, w));
        }
        // otherwise out of memory, with the events the IR's call leaves
    }
}

/// A runtime call, for one start state: the code for the arguments, then
/// the `call`.
proof fn lemma_rtcall_code_at(
    d: Option<Dst>,
    f: Rt,
    lf: LRt,
    a: Args,
    ia: Seq<Instr>,
    ov: Vec<LArg>,
    base: Reg,
    n2: Reg,
    mode: Mode,
    cert: Cert,
    lits: nat,
    g: Seq<Ty>,
    ht: HeapTys,
    env: Env,
    st: LState,
    fuel: nat,
    fs: Seq<Fun>,
)
    requires
        lrt_of(f) == Some(lf),
        args_code_ok(a, ia, ov@, base, base, n2, mode),
        stm_ok(Stm::RtCall(d, f, a), cert, lits, g),
        agree(cert, lits, g, ht, env, st, base, mode.width),
    ensures
        stm_code_ok_at(
            Stm::RtCall(d, f, a),
            ia + seq![Instr::Call(ldst_of(d), lf, ov)],
            base,
            mode,
            cert,
            lits,
            g,
            ht,
            env,
            st,
            fuel,
            fs,
        ),
{
    let w = mode.width;
    let call = seq![Instr::Call(ldst_of(d), lf, ov)];
    lemma_run_append(ia, call, st, w);
    // { the arguments have the types of f's parameters, and their sorts }
    if let Rt::Alloc(k) = f {
        // an array: the length, then the initial value of the element type
        let e = shape_of(cert, alloc_ty(d, g))->Some_0->Array_0;
        lemma_args_ok(a, seq![Ty::Int, e], cert, lits, g);
        assert(ty_sorts(seq![Ty::Int, e]) =~= lrt_params(lf));
    } else {
        lemma_str_args_ok(a, rt_params(f), cert, lits, g);
    }
    assert(args_run(ia, st, ov@, eval_args(a, env, mode), base, w));
    // a fault in the arguments: the IR's, in st's world, which is env's
    if let Evs::Vals(vs) = eval_args(a, env, mode) {
        let s1 = run(ia, st, w)->Ok_0;
        // { ov = vs }: still agrees with env
        lemma_agree_same(cert, lits, g, ht, env, st, s1, base, w);
        lemma_run_one(call[0], s1, w);
        if let Rt::Alloc(k) = f {
            lemma_array_call_at(
                d, k, lf, a, ov, vs, base, mode, cert, lits, g, ht, env, s1,
            );
        } else {
            let ts = str_tys(rt_params(f));
            lemma_args_has(a, ts, cert, lits, g, ht, env, mode);
            lemma_call_at(
                d, f, lf, ov, vs, base, mode, cert, lits, g, ht, env, s1,
            );
        }
    }
}

/// `RtCall(d, f, a)` of a `Sys` or `Lib` function, or of an array: the code
/// for the arguments, then a `call` with their operands, its result to the
/// register of `d`.
proof fn lemma_rtcall_code(
    d: Option<Dst>,
    f: Rt,
    lf: LRt,
    a: Args,
    ia: Seq<Instr>,
    ov: Vec<LArg>,
    base: Reg,
    n2: Reg,
    mode: Mode,
)
    requires
        lrt_of(f) == Some(lf),
        args_code_ok(a, ia, ov@, base, base, n2, mode),
    ensures
        stm_code_ok(
            Stm::RtCall(d, f, a),
            ia + seq![Instr::Call(ldst_of(d), lf, ov)],
            base,
            mode,
        ),
{
    let w = mode.width;
    let s = Stm::RtCall(d, f, a);
    let is = ia + seq![Instr::Call(ldst_of(d), lf, ov)];
    assert forall|cert: Cert, lits: nat, g: Seq<Ty>, ht: HeapTys, env: Env,
        st: LState, f2: nat, fs: Seq<Fun>|
        stm_ok(s, cert, lits, g) && agree(cert, lits, g, ht, env, st, base, w)
        implies #[trigger] stm_code_ok_at(
        s, is, base, mode, cert, lits, g, ht, env, st, f2, fs,
    ) by {
        lemma_rtcall_code_at(
            d, f, lf, a, ia, ov, base, n2, mode, cert, lits, g, ht, env, st,
            f2, fs,
        );
    }
}

// ===== records ==========================================================

/// The store of operand `a` to word `k` of the block register `p` points
/// to, at byte offset `k * S`, an immediate.
pub open spec fn init_store(p: Reg, k: int, a: LArg, w: Width) -> Instr {
    let off = Opd::Imm((k * word_bytes(w)) as i64);
    match a {
        LArg::Int(o) => Instr::Store(POpd::Reg(p), off, o),
        LArg::Ptr(o) => Instr::PStore(POpd::Reg(p), off, o),
    }
}

/// The stores of the operands `os` to the words of the block `p` points
/// to, in order.
pub open spec fn init_seq(p: Reg, os: Seq<LArg>, w: Width) -> Seq<Instr> {
    Seq::new(os.len(), |k: int| init_store(p, k, os[k], w))
}

/// A record `x := record(a)`, after the code for the fields: the new block
/// to a scratch register `p`, a store of each field, then `x := p`.
pub open spec fn record_seq(
    ia: Seq<Instr>,
    x: Temp,
    p: Reg,
    os: Seq<LArg>,
    nv: Vec<LArg>,
    w: Width,
) -> Seq<Instr> {
    let call = Instr::Call(Some(LDst::Ptr(p)), LRt::AllocRecord, nv);
    ia + seq![call] + init_seq(p, os, w) + seq![Instr::PMov(x, POpd::Reg(p))]
}

/// Block `b` of `alloc_record` with its first `k` words written with `vs`:
/// the rest is what the runtime left there.
pub open spec fn part_words(b: nat, vs: Seq<Val>, k: int) -> Obj {
    Obj::Words(
        Seq::new(
            vs.len(),
            |i: int|
                if i < k {
                    vs[i]
                } else {
                    junk(b, i)
                },
        ),
    )
}

/// The stores, from store `k` on:
///
/// `{ p = b;  block b is part_words(b, vs, k);  os = vs }  stores k..n
///  { block b is part_words(b, vs, n) }`
///
/// Each store is defined: `b` has `n` words, and word `k` is at byte offset
/// `k * S`.  Nothing else changes: the registers, the world and the room
/// are those of `s0`.
proof fn lemma_init_stores(
    p: Reg,
    os: Seq<LArg>,
    vs: Seq<Val>,
    s0: LState,
    h1: Heap,
    wd: World,
    room: nat,
    k: int,
    w: Width,
)
    requires
        0 <= k <= os.len(),
        larg_vals(os, s0, w) == vs,
        read_preg(s0, p) == Ptr::Ref(h1.next),
        os.len() * word_bytes(w) <= max_int(w),
    ensures
        run(
            from(init_seq(p, os, w), k),
            after_call(s0, alloc(h1, part_words(h1.next, vs, k)), wd, room),
            w,
        ) == LRes::Ok(
            after_call(
                s0,
                alloc(h1, part_words(h1.next, vs, os.len() as int)),
                wd,
                room,
            ),
        ),
    decreases os.len() - k,
{
    hide(wrap);
    let is = init_seq(p, os, w);
    let (b, n, sw) = (h1.next, os.len() as int, word_bytes(w));
    let hk = alloc(h1, part_words(b, vs, k));
    let st = after_call(s0, hk, wd, room);
    if k == n {
        lemma_from_ends(is, st, w);
        return ;
    }
    lemma_run_from(is, k, st, w);
    // { p = b, a block of n words: word k is at byte offset k * S }
    assert(0 <= k * sw < n * sw) by (nonlinear_arith)
        requires
            0 <= k < n,
            0 < sw,
    ;
    lemma_wrap_id(k * sw, w);
    lemma_word_at(hk, b, k, w);
    // { the operand holds vs[k], as in s0 }
    assert(larg_val(os[k], st, w) == vs[k]) by {
        assert(larg_vals(os, s0, w)[k] == larg_val(os[k], s0, w));
    }
    // { word k of b holds vs[k] }
    let hk1 = alloc(h1, part_words(b, vs, k + 1));
    let l = Loc { block: b, index: k as nat };
    assert(write_loc(hk, l, vs[k]) == hk1) by {
        let ws = part_words(b, vs, k)->Words_0;
        let ws1 = part_words(b, vs, k + 1)->Words_0;
        assert(ws.update(k, vs[k]) =~= ws1);
        assert(hk.blocks.insert(b, Obj::Words(ws1)) =~= hk1.blocks);
    }
    assert(with_heap(st, hk1) == after_call(s0, hk1, wd, room));
    lemma_init_stores(p, os, vs, s0, h1, wd, room, k + 1, w);
}

/// `p = call alloc_record(n)`: no room, or the new block of `n` unspecified
/// words at `next`, its address in `p`, the room less its bytes, and
/// nothing else changed.
proof fn lemma_alloc_record_step(
    p: Reg,
    nv: Vec<LArg>,
    n: nat,
    s1: LState,
    w: Width,
)
    requires
        nv@ == seq![LArg::Int(Opd::Imm(n as i64))],
        n * word_bytes(w) <= max_int(w),
    ensures
        ({
            let b = s1.heap.next;
            let sz = obj_bytes(fresh_words(b, n), w);
            let call = Instr::Call(Some(LDst::Ptr(p)), LRt::AllocRecord, nv);
            step(call, s1, w) == if sz > s1.room {
                LRes::OutOfMemory(s1.world)
            } else {
                LRes::Ok(
                    after_call(
                        set_preg(s1, p, Ptr::Ref(b)),
                        alloc(s1.heap, fresh_words(b, n)),
                        s1.world,
                        (s1.room - sz) as nat,
                    ),
                )
            }
        }),
{
    reveal(call_step);
    reveal(set_preg);
    // { the operand is the immediate n, an iW }
    assert(n <= n * word_bytes(w)) by (nonlinear_arith)
        requires
            0 < word_bytes(w),
    ;
    lemma_wrap_id(n as int, w);
    assert(larg_vals(nv@, s1, w) =~= seq![Val::Int(n as int)]);
    assert(larg_sorts(nv@) =~= seq![Sort::Int]);
}

/// `x := record(a)`, for one start state: the code for the fields, then
/// `alloc_record(n)` into `p`, a store of each field, and `x := p`.
///
/// Between the call and the last store, the heap has a block that the
/// IR's memory has not yet: the states do not agree there, and the proof
/// follows the block word by word (`lemma_init_stores`).  At the end it
/// holds the fields, as the IR's new record does, and the states agree
/// again for the heap typing extended with it.
proof fn lemma_record_code_at(
    x: Temp,
    a: Args,
    ia: Seq<Instr>,
    ov: Vec<LArg>,
    nv: Vec<LArg>,
    p: Reg,
    base: Reg,
    mode: Mode,
    cert: Cert,
    lits: nat,
    g: Seq<Ty>,
    ht: HeapTys,
    env: Env,
    st: LState,
    fuel: nat,
    fs: Seq<Fun>,
)
    requires
        args_code_ok(a, ia, ov@, base, base, p, mode),
        nv@ == seq![LArg::Int(Opd::Imm(ov@.len() as i64))],
        ov@.len() * word_bytes(mode.width) <= max_int(mode.width),
        stm_ok(
            Stm::RtCall(Some(Dst::Ptr(x)), Rt::Alloc(Alloc::Record), a),
            cert,
            lits,
            g,
        ),
        agree(cert, lits, g, ht, env, st, base, mode.width),
    ensures
        stm_code_ok_at(
            Stm::RtCall(Some(Dst::Ptr(x)), Rt::Alloc(Alloc::Record), a),
            record_seq(ia, x, p, ov@, nv, mode.width),
            base,
            mode,
            cert,
            lits,
            g,
            ht,
            env,
            st,
            fuel,
            fs,
        ),
{
    let w = mode.width;
    let d = Some(Dst::Ptr(x));
    let os = ov@;
    let call = seq![Instr::Call(Some(LDst::Ptr(p)), LRt::AllocRecord, nv)];
    let (stores, mv) = (init_seq(p, os, w), seq![Instr::PMov(x, POpd::Reg(p))]);
    lemma_run_append(ia + call + stores, mv, st, w);
    lemma_run_append(ia + call, stores, st, w);
    lemma_run_append(ia, call, st, w);
    // { the fields have the types of the record's fields }
    let t = alloc_ty(d, g);
    let fts = shape_of(cert, t)->Some_0->Record_0;
    lemma_args_ok(a, fts@, cert, lits, g);
    assert(args_run(ia, st, os, eval_args(a, env, mode), base, w));
    // a fault in the fields: the IR's, in st's world, which is env's
    if let Evs::Vals(vs) = eval_args(a, env, mode) {
        let s1 = run(ia, st, w)->Ok_0;
        // { os = vs }: still agrees with env
        lemma_agree_same(cert, lits, g, ht, env, st, s1, base, w);
        let ht2 = lemma_alloc_call_has(
            Alloc::Record,
            d,
            a,
            vs,
            env,
            mode,
            cert,
            lits,
            g,
            ht,
        );
        reveal(rt_call);
        let (m, h1, b, n) = (env.mem, s1.heap, s1.heap.next, os.len());
        let m2 = alloc(m, Obj::Words(vs));
        let env2 = after(env, m2, env.world);
        lemma_give(env2, d, Some(Val::Ptr(Ptr::Ref(m.next))));
        // p = call alloc_record(n)
        lemma_run_one(call[0], s1, w);
        lemma_alloc_record_step(p, nv, n, s1, w);
        let sz = obj_bytes(fresh_words(b, n), w);
        // no room: out of memory, with the events of the IR's call
        if sz <= s1.room {
            // { p = b, a new block of n words;  os = vs, as they are below p }
            let room2 = (s1.room - sz) as nat;
            let s0 = set_preg(s1, p, Ptr::Ref(b));
            lemma_set_preg(s1, p, Ptr::Ref(b));
            assert forall|k: int| 0 <= k < n implies larg_val(os[k], s0, w)
                == larg_val(os[k], s1, w) by {
                assert(larg_below(os[k], p));
            }
            assert(larg_vals(os, s0, w) =~= vs) by {
                assert forall|k: int| 0 <= k < n implies #[trigger] larg_vals(
                    os,
                    s0,
                    w,
                )[k] == vs[k] by {
                    assert(larg_vals(os, s1, w)[k] == larg_val(os[k], s1, w));
                }
            }
            // the stores: { block b holds vs }
            assert(part_words(b, vs, 0) == fresh_words(b, n)) by {
                let ws = part_words(b, vs, 0)->Words_0;
                assert(ws =~= fresh_words(b, n)->Words_0);
            }
            lemma_init_stores(p, os, vs, s0, h1, s1.world, room2, 0, w);
            lemma_from_ends(stores, s0, w);
            assert(part_words(b, vs, n as int) == Obj::Words(vs)) by {
                assert(part_words(b, vs, n as int)->Words_0 =~= vs);
            }
            let hn = alloc(h1, Obj::Words(vs));
            let sn = after_call(s0, hn, s1.world, room2);
            // { the heap lays out the IR's new record: it is its fields }
            lemma_agree_same(cert, lits, g, ht, env, s1, s0, base, w);
            lemma_rel_alloc(cert, ht, m, h1, w, Obj::Words(vs), t);
            lemma_agree_after(
                cert,
                lits,
                g,
                ht,
                ht2,
                env,
                s0,
                m2,
                hn,
                env.world,
                room2,
                base,
                w,
            );
            // { agree(env2, sn) for ht2 };  x := p
            lemma_run_one(mv[0], sn, w);
            let q = Ptr::Ref(m.next);
            lemma_agree_set_ptr(cert, lits, g, ht2, env2, sn, x, q, base, w);
            let (e3, s3) = (set_ptr(env2, x, q), set_preg(sn, x, q));
            assert(agree(cert, lits, g, ht2, e3, s3, base, w));
        }
    }
}

/// `x := record(a)`: the code for the fields, then `alloc_record(n)` into
/// a scratch register `p`, a store of each field, and `x := p`.
proof fn lemma_record_code(
    x: Temp,
    a: Args,
    ia: Seq<Instr>,
    ov: Vec<LArg>,
    nv: Vec<LArg>,
    p: Reg,
    base: Reg,
    mode: Mode,
)
    requires
        args_code_ok(a, ia, ov@, base, base, p, mode),
        nv@ == seq![LArg::Int(Opd::Imm(ov@.len() as i64))],
        ov@.len() * word_bytes(mode.width) <= max_int(mode.width),
    ensures
        stm_code_ok(
            Stm::RtCall(Some(Dst::Ptr(x)), Rt::Alloc(Alloc::Record), a),
            record_seq(ia, x, p, ov@, nv, mode.width),
            base,
            mode,
        ),
{
    let w = mode.width;
    let s = Stm::RtCall(Some(Dst::Ptr(x)), Rt::Alloc(Alloc::Record), a);
    let is = record_seq(ia, x, p, ov@, nv, w);
    assert forall|cert: Cert, lits: nat, g: Seq<Ty>, ht: HeapTys, env: Env,
        st: LState, f2: nat, fs: Seq<Fun>|
        stm_ok(s, cert, lits, g) && agree(cert, lits, g, ht, env, st, base, w)
        implies #[trigger] stm_code_ok_at(
        s, is, base, mode, cert, lits, g, ht, env, st, f2, fs,
    ) by {
        lemma_record_code_at(
            x, a, ia, ov, nv, p, base, mode, cert, lits, g, ht, env, st, f2, fs,
        );
    }
}

/// Compile `x := record(a)` (decisions 23, 40, 42): the code for the
/// fields, `alloc_record(n)` into the scratch register `p`, a store of
/// each field, then `x := p`.  `None` if registers run out, or if the
/// record's bytes are not an `iW` (no such record fits in memory).
fn compile_record(x: Temp, a: &Args, base: Reg, mode: Mode) -> (r: Option<
    Vec<Instr>,
>)
    requires
        args_below(*a, base),
    ensures
        r matches Some(is) ==> stm_code_ok(
            Stm::RtCall(Some(Dst::Ptr(x)), Rt::Alloc(Alloc::Record), *a),
            is@,
            base,
            mode,
        ),
{
    let w = mode.width;
    let ca = compile_args(a, base, base, mode)?;
    let p = ca.next;
    let n = ca.opds.len();
    let s = word_size(w);
    if n > 0x1000_0000 {
        return None;
    }
    let bytes = (n as i64) * s;
    if !fits(bytes, w) {
        return None;
    }
    let ghost (ia, os) = (ca.instrs@, ca.opds@);
    let nv: Vec<LArg> = vec![LArg::Int(Opd::Imm(n as i64))];
    proof {
        assert(nv@ =~= seq![LArg::Int(Opd::Imm(os.len() as i64))]);
        lemma_record_code(x, *a, ia, ca.opds, nv, p, base, mode);
    }
    let ghost head = ia + seq![
        Instr::Call(Some(LDst::Ptr(p)), LRt::AllocRecord, nv),
    ];
    let mut is = ca.instrs;
    is.push(Instr::Call(Some(LDst::Ptr(p)), LRt::AllocRecord, nv));
    let ops = ca.opds;
    let mut k: usize = 0;
    while k < n
        invariant
            k <= n,
            n == ops@.len(),
            ops@ == os,
            s as int == word_bytes(w),
            bytes as int == n * word_bytes(w),
            n <= 0x1000_0000,
            is@ == head + init_seq(p, os, w).subrange(0, k as int),
        decreases n - k,
    {
        proof {
            assert(k * word_bytes(w) <= n * word_bytes(w)) by (nonlinear_arith)
                requires
                    k <= n,
                    0 < word_bytes(w),
            ;
        }
        let off = Opd::Imm((k as i64) * s);
        let i = match ops[k] {
            LArg::Int(o) => Instr::Store(POpd::Reg(p), off, o),
            LArg::Ptr(o) => Instr::PStore(POpd::Reg(p), off, o),
        };
        proof {
            assert(i == init_store(p, k as int, os[k as int], w));
        }
        let ghost before = is@;
        is.push(i);
        proof {
            let all = init_seq(p, os, w);
            assert(all.subrange(0, k + 1) =~= all.subrange(0, k as int).push(
                i,
            ));
            assert(is@ =~= before.push(i));
        }
        k += 1;
    }
    let ghost before = is@;
    is.push(Instr::PMov(x, POpd::Reg(p)));
    proof {
        let all = init_seq(p, os, w);
        assert(all.subrange(0, n as int) =~= all);
        assert(is@ =~= record_seq(ia, x, p, os, nv, w));
    }
    Some(is)
}

// ===== straight-line statements =========================================

/// Statements without control flow: they compile to one basic block.  A
/// runtime call is one instruction (a `call` is not a terminator).
pub open spec fn straight(s: Stm) -> bool
    decreases s,
{
    match s {
        Stm::Nop => true,
        Stm::Move(_, _) => true,
        Stm::PMove(_, _) => true,
        Stm::Store(_, _) => true,
        Stm::RtCall(_, _, _) => true,
        Stm::Seq(a, b) => straight(*a) && straight(*b),
        _ => false,
    }
}

/// The function code generation calls for `f`, if it calls one.
pub fn lrt_of_exec(f: Rt) -> (r: Option<LRt>)
    ensures
        r == lrt_of(f),
{
    match f {
        Rt::Sys(g) => Some(LRt::Sys(g)),
        Rt::Lib(g) => Some(LRt::Lib(g)),
        Rt::Alloc(Alloc::Array) => Some(LRt::InitArray),
        Rt::Alloc(Alloc::ArrayPtr) => Some(LRt::InitArrayPtr),
        Rt::Alloc(Alloc::Record) => None,
    }
}

pub fn is_straight(s: &Stm) -> (r: bool)
    ensures
        r == straight(*s),
    decreases *s,
{
    match s {
        Stm::Nop | Stm::Move(_, _) | Stm::PMove(_, _) | Stm::Store(_, _) => {
            true
        },
        Stm::RtCall(_, _, _) => true,
        Stm::Seq(a, b) => is_straight(a) && is_straight(b),
        _ => false,
    }
}

/// `r` is the end for want of room for an object, with events that are a
/// prefix of `evs`.
pub open spec fn oom_within(r: LRes, evs: Seq<Event>) -> bool {
    r matches LRes::OutOfMemory(wd) && prefix(wd.events, evs)
}

/// The machine's result `r` ends as the IR's outcome `o` does, for a heap
/// typing that extends `ht`:
///
/// - `o` ends normally in `env2`:  `r` is a state that agrees with `env2`;
/// - `o` faults or exits:          `r` does the same, in the same world;
///
/// or `r` runs out of memory, with a prefix of `o`'s events.  Straight-line
/// code neither breaks nor times out.
pub open spec fn ends_as(
    o: Outcome,
    r: LRes,
    cert: Cert,
    lits: nat,
    g: Seq<Ty>,
    ht: HeapTys,
    base: Reg,
    w: Width,
) -> bool {
    ||| oom_within(r, events_of(o))
    ||| match o {
        Outcome::Done(env2) => {
            &&& r is Ok
            &&& agree_grown(cert, lits, g, ht, env2, r->Ok_0, base, w)
        },
        Outcome::Fault(e, wd) => r == LRes::Fault(e, wd),
        Outcome::Exit(c, wd) => r == LRes::Exit(c, wd),
        _ => false,
    }
}

/// The Hoare triple of statement code, for a certificate `cert` under
/// which `s` is well-typed, a heap typing `ht`, and a state `env` of the
/// IR and a machine state `st` that agree below `base`:
///
/// - if `s` ends in `env2`:      `{ st } is { agree_grown(env2, ·) }`
/// - if `s` faults or exits:     `{ st } is { the same, in the same world }`
///
/// or `{ st } is { out of memory, with a prefix of the IR's events }`
/// (`ends_as`).
pub open spec fn stm_code_ok_at(
    s: Stm,
    is: Seq<Instr>,
    base: Reg,
    mode: Mode,
    cert: Cert,
    lits: nat,
    g: Seq<Ty>,
    ht: HeapTys,
    env: Env,
    st: LState,
    f: nat,
    fs: Seq<Fun>,
) -> bool {
    let w = mode.width;
    ends_as(
        exec(s, env, f, mode, fs),
        run(is, st, w),
        cert,
        lits,
        g,
        ht,
        base,
        w,
    )
}

pub open spec fn stm_code_ok(
    s: Stm,
    is: Seq<Instr>,
    base: Reg,
    mode: Mode,
) -> bool {
    let w = mode.width;
    forall|cert: Cert, lits: nat, g: Seq<Ty>, ht: HeapTys, env: Env,
        st: LState, f: nat, fs: Seq<Fun>|
        stm_ok(s, cert, lits, g) && agree(cert, lits, g, ht, env, st, base, w)
            ==> #[trigger] stm_code_ok_at(
            s, is, base, mode, cert, lits, g, ht, env, st, f, fs,
        )
}

/// `t := e`: the code for `e`, then a copy into `t`.
proof fn lemma_move_code(
    t: Temp,
    e: Exp,
    ie: Seq<Instr>,
    o: Opd,
    base: Reg,
    n2: Reg,
    mode: Mode,
)
    requires
        exp_code_ok(e, ie, o, base, base, n2, mode),
    ensures
        stm_code_ok(Stm::Move(t, e), ie + seq![Instr::Mov(t, o)], base, mode),
{
    let w = mode.width;
    let s = Stm::Move(t, e);
    let mv = seq![Instr::Mov(t, o)];
    let is = ie + mv;
    assert forall|cert: Cert, lits: nat, g: Seq<Ty>, ht: HeapTys, env: Env,
        st: LState, f: nat, fs: Seq<Fun>|
        stm_ok(s, cert, lits, g) && agree(cert, lits, g, ht, env, st, base, w)
        implies #[trigger] stm_code_ok_at(
        s, is, base, mode, cert, lits, g, ht, env, st, f, fs,
    ) by {
        lemma_run_append(ie, mv, st, w);
        // { exp_ok(e) }
        assert(computes(ie, st, o, eval(e, env, mode), base, w));
        if let Ev::Val(v) = eval(e, env, mode) {
            let s1 = run(ie, st, w)->Ok_0;
            // { o = v, agree(env, ·) }
            lemma_agree_same(cert, lits, g, ht, env, st, s1, base, w);
            lemma_run_one(mv[0], s1, w);
            // { t = v }: agrees with the IR's  env[t := v]
            lemma_agree_set(cert, lits, g, ht, env, s1, t, v, base, w);
            let (env2, s2) = (set_temp(env, t, v), set_reg(s1, t, v));
            lemma_agree_grown(cert, lits, g, ht, env2, s2, base, w);
        }
    }
}

/// `x := p` for a pointer temporary `x`: the code for `p`, then a copy
/// into `x`.  The pointer has `x`'s type, so the IR's state stays
/// well-typed.
proof fn lemma_pmove_code(
    x: Temp,
    p: PExp,
    ip: Seq<Instr>,
    o: POpd,
    base: Reg,
    n2: Reg,
    mode: Mode,
)
    requires
        pexp_code_ok(p, ip, o, base, base, n2, mode),
    ensures
        stm_code_ok(Stm::PMove(x, p), ip + seq![Instr::PMov(x, o)], base, mode),
{
    let w = mode.width;
    let s = Stm::PMove(x, p);
    let mv = seq![Instr::PMov(x, o)];
    let is = ip + mv;
    assert forall|cert: Cert, lits: nat, g: Seq<Ty>, ht: HeapTys, env: Env,
        st: LState, f: nat, fs: Seq<Fun>|
        stm_ok(s, cert, lits, g) && agree(cert, lits, g, ht, env, st, base, w)
        implies #[trigger] stm_code_ok_at(
        s, is, base, mode, cert, lits, g, ht, env, st, f, fs,
    ) by {
        lemma_run_append(ip, mv, st, w);
        // { x has a pointer type t, and p has type t }
        let t = ptr_ty(g, x)->Some_0;
        lemma_p_has(p, t, cert, lits, g, ht, env, mode);
        assert(pcomputes(ip, st, o, peval(p, env, mode), base, w));
        if let PEv::Val(v) = peval(p, env, mode) {
            let s1 = run(ip, st, w)->Ok_0;
            // { o = v, agree(env, ·) },  v has type t
            lemma_agree_same(cert, lits, g, ht, env, st, s1, base, w);
            lemma_run_one(mv[0], s1, w);
            // { x = v }: agrees with the IR's  env[x := v]
            lemma_agree_set_ptr(cert, lits, g, ht, env, s1, x, v, base, w);
            let (env2, s2) = (set_ptr(env, x, v), set_preg(s1, x, v));
            lemma_agree_grown(cert, lits, g, ht, env2, s2, base, w);
        }
    }
}

/// `a := e` for an integer, for one start state: the code for `a`, for `e`,
/// then a store to the word `a` finds.  The value has the place's type, so
/// the IR's state stays well-typed, and the heap lays it out.
proof fn lemma_store_code_at(
    a: Addr,
    e: Exp,
    ia: Seq<Instr>,
    ie: Seq<Instr>,
    po: POpd,
    off: Opd,
    ov: Opd,
    base: Reg,
    n1: Reg,
    n2: Reg,
    mode: Mode,
    cert: Cert,
    lits: nat,
    g: Seq<Ty>,
    ht: HeapTys,
    env: Env,
    st: LState,
    f: nat,
    fs: Seq<Fun>,
)
    requires
        addr_code_ok(a, ia, po, off, base, base, n1, mode),
        exp_code_ok(e, ie, ov, base, n1, n2, mode),
        stm_ok(Stm::Store(a, Arg::Int(e)), cert, lits, g),
        agree(cert, lits, g, ht, env, st, base, mode.width),
    ensures
        stm_code_ok_at(
            Stm::Store(a, Arg::Int(e)),
            ia + ie + seq![Instr::Store(po, off, ov)],
            base,
            mode,
            cert,
            lits,
            g,
            ht,
            env,
            st,
            f,
            fs,
        ),
{
    let w = mode.width;
    let sw = seq![Instr::Store(po, off, ov)];
    lemma_run_append(ia + ie, sw, st, w);
    lemma_run_append(ia, ie, st, w);
    // { addr_ty(a) = Int, exp_ok(e) }
    assert(finds(ia, st, po, off, eval_addr(a, env, mode), cert, ht, base, w));
    if let LEv::Loc(l) = eval_addr(a, env, mode) {
        let s1 = run(ia, st, w)->Ok_0;
        // { po, off point to the word of l }: still agrees with env
        lemma_agree_same(cert, lits, g, ht, env, st, s1, base, w);
        assert(computes(ie, s1, ov, eval(e, env, mode), n1, w));
        if let Ev::Val(x) = eval(e, env, mode) {
            let s2 = run(ie, s1, w)->Ok_0;
            // { ov = x;  po, off kept, as they are below n1 }
            assert(popd_val(po, s2) == popd_val(po, s1)) by {
                if let POpd::Reg(r) = po {
                    assert(read_preg(s1, r) == read_preg(s2, r));
                }
            }
            assert(opd_val(off, s2, w) == opd_val(off, s1, w)) by {
                if let Opd::Reg(r) = off {
                    assert(read_reg(s1, r, w) == read_reg(s2, r, w));
                }
            }
            lemma_same_mono(s1, s2, n1, base, w);
            lemma_agree_same(cert, lits, g, ht, env, s1, s2, base, w);
            lemma_run_one(sw[0], s2, w);
            // { the word of l holds x }: agrees with the IR's  l := x
            lemma_addr_has(a, Ty::Int, cert, lits, g, ht, env, mode);
            let v = Val::Int(x);
            lemma_agree_write(
                cert,
                lits,
                g,
                ht,
                env,
                s2,
                base,
                w,
                l,
                v,
                Ty::Int,
            );
            let env2 = with_mem(env, write_loc(env.mem, l, v));
            let s3 = with_heap(s2, write_loc(s2.heap, lay_loc(cert, ht, l), v));
            lemma_agree_grown(cert, lits, g, ht, env2, s3, base, w);
        }
    }
}

/// `a := e` for an integer: the code for `a`, for `e`, then `store iW`.
proof fn lemma_store_code(
    a: Addr,
    e: Exp,
    ia: Seq<Instr>,
    ie: Seq<Instr>,
    po: POpd,
    off: Opd,
    ov: Opd,
    base: Reg,
    n1: Reg,
    n2: Reg,
    mode: Mode,
)
    requires
        addr_code_ok(a, ia, po, off, base, base, n1, mode),
        exp_code_ok(e, ie, ov, base, n1, n2, mode),
    ensures
        stm_code_ok(
            Stm::Store(a, Arg::Int(e)),
            ia + ie + seq![Instr::Store(po, off, ov)],
            base,
            mode,
        ),
{
    let w = mode.width;
    let s = Stm::Store(a, Arg::Int(e));
    let is = ia + ie + seq![Instr::Store(po, off, ov)];
    assert forall|cert: Cert, lits: nat, g: Seq<Ty>, ht: HeapTys, env: Env,
        st: LState, f: nat, fs: Seq<Fun>|
        stm_ok(s, cert, lits, g) && agree(cert, lits, g, ht, env, st, base, w)
        implies #[trigger] stm_code_ok_at(
        s, is, base, mode, cert, lits, g, ht, env, st, f, fs,
    ) by {
        lemma_store_code_at(
            a,
            e,
            ia,
            ie,
            po,
            off,
            ov,
            base,
            n1,
            n2,
            mode,
            cert,
            lits,
            g,
            ht,
            env,
            st,
            f,
            fs,
        );
    }
}

/// `a := p` for a pointer, for one start state: as for an integer, with a
/// pointer of the place's type.
proof fn lemma_pstore_code_at(
    a: Addr,
    p: PExp,
    ia: Seq<Instr>,
    ip: Seq<Instr>,
    po: POpd,
    off: Opd,
    ov: POpd,
    base: Reg,
    n1: Reg,
    n2: Reg,
    mode: Mode,
    cert: Cert,
    lits: nat,
    g: Seq<Ty>,
    ht: HeapTys,
    env: Env,
    st: LState,
    f: nat,
    fs: Seq<Fun>,
)
    requires
        addr_code_ok(a, ia, po, off, base, base, n1, mode),
        pexp_code_ok(p, ip, ov, base, n1, n2, mode),
        stm_ok(Stm::Store(a, Arg::Ptr(p)), cert, lits, g),
        agree(cert, lits, g, ht, env, st, base, mode.width),
    ensures
        stm_code_ok_at(
            Stm::Store(a, Arg::Ptr(p)),
            ia + ip + seq![Instr::PStore(po, off, ov)],
            base,
            mode,
            cert,
            lits,
            g,
            ht,
            env,
            st,
            f,
            fs,
        ),
{
    let w = mode.width;
    let sw = seq![Instr::PStore(po, off, ov)];
    let t = addr_ty(a, cert, lits, g)->Some_0;
    lemma_run_append(ia + ip, sw, st, w);
    lemma_run_append(ia, ip, st, w);
    // { addr_ty(a) = t, and p has type t }
    lemma_p_has(p, t, cert, lits, g, ht, env, mode);
    assert(finds(ia, st, po, off, eval_addr(a, env, mode), cert, ht, base, w));
    if let LEv::Loc(l) = eval_addr(a, env, mode) {
        let s1 = run(ia, st, w)->Ok_0;
        // { po, off point to the word of l }: still agrees with env
        lemma_agree_same(cert, lits, g, ht, env, st, s1, base, w);
        assert(pcomputes(ip, s1, ov, peval(p, env, mode), n1, w));
        if let PEv::Val(y) = peval(p, env, mode) {
            let s2 = run(ip, s1, w)->Ok_0;
            // { ov = y, of type t;  po, off kept, as they are below n1 }
            assert(popd_val(po, s2) == popd_val(po, s1)) by {
                if let POpd::Reg(r) = po {
                    assert(read_preg(s1, r) == read_preg(s2, r));
                }
            }
            assert(opd_val(off, s2, w) == opd_val(off, s1, w)) by {
                if let Opd::Reg(r) = off {
                    assert(read_reg(s1, r, w) == read_reg(s2, r, w));
                }
            }
            lemma_same_mono(s1, s2, n1, base, w);
            lemma_agree_same(cert, lits, g, ht, env, s1, s2, base, w);
            lemma_run_one(sw[0], s2, w);
            // { the word of l holds y }: agrees with the IR's  l := y
            lemma_addr_has(a, t, cert, lits, g, ht, env, mode);
            let v = Val::Ptr(y);
            lemma_agree_write(cert, lits, g, ht, env, s2, base, w, l, v, t);
            let env2 = with_mem(env, write_loc(env.mem, l, v));
            let s3 = with_heap(s2, write_loc(s2.heap, lay_loc(cert, ht, l), v));
            lemma_agree_grown(cert, lits, g, ht, env2, s3, base, w);
        }
    }
}

/// `a := p` for a pointer: the code for `a`, for `p`, then `store ptr`.
proof fn lemma_pstore_code(
    a: Addr,
    p: PExp,
    ia: Seq<Instr>,
    ip: Seq<Instr>,
    po: POpd,
    off: Opd,
    ov: POpd,
    base: Reg,
    n1: Reg,
    n2: Reg,
    mode: Mode,
)
    requires
        addr_code_ok(a, ia, po, off, base, base, n1, mode),
        pexp_code_ok(p, ip, ov, base, n1, n2, mode),
    ensures
        stm_code_ok(
            Stm::Store(a, Arg::Ptr(p)),
            ia + ip + seq![Instr::PStore(po, off, ov)],
            base,
            mode,
        ),
{
    let w = mode.width;
    let s = Stm::Store(a, Arg::Ptr(p));
    let is = ia + ip + seq![Instr::PStore(po, off, ov)];
    assert forall|cert: Cert, lits: nat, g: Seq<Ty>, ht: HeapTys, env: Env,
        st: LState, f: nat, fs: Seq<Fun>|
        stm_ok(s, cert, lits, g) && agree(cert, lits, g, ht, env, st, base, w)
        implies #[trigger] stm_code_ok_at(
        s, is, base, mode, cert, lits, g, ht, env, st, f, fs,
    ) by {
        lemma_pstore_code_at(
            a,
            p,
            ia,
            ip,
            po,
            off,
            ov,
            base,
            n1,
            n2,
            mode,
            cert,
            lits,
            g,
            ht,
            env,
            st,
            f,
            fs,
        );
    }
}

/// `a; b`: the code for `a`, then for `b`.
proof fn lemma_seq_code(
    a: Stm,
    b: Stm,
    ia: Seq<Instr>,
    ib: Seq<Instr>,
    base: Reg,
    mode: Mode,
)
    requires
        stm_code_ok(a, ia, base, mode),
        stm_code_ok(b, ib, base, mode),
    ensures
        stm_code_ok(Stm::Seq(Box::new(a), Box::new(b)), ia + ib, base, mode),
{
    let w = mode.width;
    let s = Stm::Seq(Box::new(a), Box::new(b));
    let is = ia + ib;
    assert forall|cert: Cert, lits: nat, g: Seq<Ty>, ht: HeapTys, env: Env,
        st: LState, f: nat, fs: Seq<Fun>|
        stm_ok(s, cert, lits, g) && agree(cert, lits, g, ht, env, st, base, w)
        implies #[trigger] stm_code_ok_at(
        s, is, base, mode, cert, lits, g, ht, env, st, f, fs,
    ) by {
        lemma_run_append(ia, ib, st, w);
        assert(stm_code_ok_at(
            a, ia, base, mode, cert, lits, g, ht, env, st, f, fs,
        ));
        let oa = exec(a, env, f, mode, fs);
        if run(ia, st, w) is OutOfMemory {
            // { out of memory, with a prefix of a's events }, which lead
            // to those of `a; b`
            if let Outcome::Done(env1) = oa {
                let wd = run(ia, st, w)->OutOfMemory_0;
                let ob = exec(b, env1, f, mode, fs);
                lemma_events_grow(b, env1, f, mode, fs);
                lemma_prefix_trans(wd.events, env1.world.events, events_of(ob));
            }
        } else if let Outcome::Done(env1) = oa {
            let s1 = run(ia, st, w)->Ok_0;
            // { agree(env1, ·) for a heap typing ht1 that extends ht }
            let ht1 = choose|ht1: HeapTys|
                grows(ht, ht1) && agree(cert, lits, g, ht1, env1, s1, base, w);
            assert(stm_code_ok_at(
                b, ib, base, mode, cert, lits, g, ht1, env1, s1, f, fs,
            ));
            if let Outcome::Done(env2) = exec(b, env1, f, mode, fs) {
                if run(ib, s1, w) is Ok {
                    let s2 = run(ib, s1, w)->Ok_0;
                    // { agree(env2, ·) for a heap typing ht2 that extends
                    //   ht1 }
                    let ht2 = choose|ht2: HeapTys|
                        grows(ht1, ht2)
                            && agree(cert, lits, g, ht2, env2, s2, base, w);
                    lemma_grows_trans(ht, ht1, ht2);
                    assert(agree(cert, lits, g, ht2, env2, s2, base, w));
                }
            }
        }
    }
}

/// Compile a straight-line statement whose temporaries are below `base`,
/// with scratch registers from `base` up.
pub fn compile_stm(s: &Stm, base: Reg, mode: Mode) -> (r: Option<Vec<Instr>>)
    requires
        straight(*s),
        stm_below(*s, base),
    ensures
        r matches Some(is) ==> stm_code_ok(*s, is@, base, mode),
    decreases *s,
{
    match s {
        Stm::Nop => Some(Vec::new()),
        Stm::Move(t, e) => {
            let ce = compile_exp(e, base, base, mode)?;
            let ghost ie = ce.instrs@;
            proof {
                lemma_move_code(*t, *e, ie, ce.opd, base, ce.next, mode);
            }
            let mut is = ce.instrs;
            is.push(Instr::Mov(*t, ce.opd));
            proof {
                assert(is@ =~= ie + seq![Instr::Mov(*t, ce.opd)]);
            }
            Some(is)
        },
        Stm::PMove(x, p) => {
            let cp = compile_pexp(p, base, base, mode)?;
            let ghost ip = cp.instrs@;
            proof {
                lemma_pmove_code(*x, *p, ip, cp.opd, base, cp.next, mode);
            }
            let mut is = cp.instrs;
            is.push(Instr::PMov(*x, cp.opd));
            proof {
                assert(is@ =~= ip + seq![Instr::PMov(*x, cp.opd)]);
            }
            Some(is)
        },
        Stm::Store(a, v) => {
            let ca = compile_addr(a, base, base, mode)?;
            let ghost ia = ca.instrs@;
            let (po, off, n1) = (ca.ptr, ca.off, ca.next);
            let mut is = ca.instrs;
            match v {
                Arg::Int(e) => {
                    let ce = compile_exp(e, base, n1, mode)?;
                    let ghost ie = ce.instrs@;
                    let sw = Instr::Store(po, off, ce.opd);
                    proof {
                        lemma_store_code(
                            *a,
                            *e,
                            ia,
                            ie,
                            po,
                            off,
                            ce.opd,
                            base,
                            n1,
                            ce.next,
                            mode,
                        );
                    }
                    let mut ie2 = ce.instrs;
                    is.append(&mut ie2);
                    is.push(sw);
                    proof {
                        assert(is@ =~= ia + ie + seq![sw]);
                    }
                },
                Arg::Ptr(p) => {
                    let cp = compile_pexp(p, base, n1, mode)?;
                    let ghost ip = cp.instrs@;
                    let sw = Instr::PStore(po, off, cp.opd);
                    proof {
                        lemma_pstore_code(
                            *a,
                            *p,
                            ia,
                            ip,
                            po,
                            off,
                            cp.opd,
                            base,
                            n1,
                            cp.next,
                            mode,
                        );
                    }
                    let mut ip2 = cp.instrs;
                    is.append(&mut ip2);
                    is.push(sw);
                    proof {
                        assert(is@ =~= ia + ip + seq![sw]);
                    }
                },
            }
            Some(is)
        },
        Stm::Seq(a, b) => {
            let ia = compile_stm(a, base, mode)?;
            let ib = compile_stm(b, base, mode)?;
            proof {
                lemma_seq_code(**a, **b, ia@, ib@, base, mode);
            }
            let ghost all = ia@ + ib@;
            let mut is = ia;
            let mut ib = ib;
            is.append(&mut ib);
            proof {
                assert(is@ =~= all);
            }
            Some(is)
        },
        Stm::RtCall(d, f, a) => {
            if let Rt::Alloc(Alloc::Record) = f {
                // expanded into an allocation and stores; a well-typed
                // record goes to a pointer temporary
                let x = match d {
                    Some(Dst::Ptr(x)) => *x,
                    _ => return None,
                };
                let is = compile_record(x, a, base, mode)?;
                proof {
                    let r = Rt::Alloc(Alloc::Record);
                    assert(*s == Stm::RtCall(Some(Dst::Ptr(x)), r, *a));
                }
                return Some(is);
            }
            let lf = lrt_of_exec(*f)?;
            let ca = compile_args(a, base, base, mode)?;
            let ld = match d {
                Some(Dst::Int(t)) => Some(LDst::Int(*t)),
                Some(Dst::Ptr(x)) => Some(LDst::Ptr(*x)),
                None => None,
            };
            let ghost ia = ca.instrs@;
            let ov = ca.opds;
            proof {
                lemma_rtcall_code(*d, *f, lf, *a, ia, ov, base, ca.next, mode);
                assert(ld == ldst_of(*d));
            }
            let ghost all = ia + seq![Instr::Call(ld, lf, ov)];
            let mut is = ca.instrs;
            is.push(Instr::Call(ld, lf, ov));
            proof {
                assert(is@ =~= all);
            }
            Some(is)
        },
        _ => None,
    }
}

// ===== whole straight-line programs =====================================

pub fn max_reg(x: Reg, y: Reg) -> (r: Reg)
    ensures
        r >= x,
        r >= y,
{
    if x < y {
        y
    } else {
        x
    }
}

/// A register bound for the temporaries of `p`.
fn pexp_bound(p: &PExp) -> (r: Option<Reg>)
    ensures
        r matches Some(n) ==> pexp_below(*p, n),
    decreases *p,
{
    match p {
        PExp::Temp(x) => if *x < u32::MAX {
            Some(*x + 1)
        } else {
            None
        },
        PExp::Load(a) => addr_bound(a),
        _ => Some(0),
    }
}

/// A register bound for the temporaries of `a`.
fn addr_bound(a: &Addr) -> (r: Option<Reg>)
    ensures
        r matches Some(n) ==> addr_below(*a, n),
    decreases *a,
{
    match a {
        Addr::Field(p, _) => pexp_bound(p),
        Addr::Elem(p, i) => {
            let (x, y) = (pexp_bound(p)?, exp_bound(i)?);
            let m = max_reg(x, y);
            proof {
                lemma_pexp_below_mono(*p, x, m);
                lemma_exp_below_mono(*i, y, m);
            }
            Some(m)
        },
    }
}

/// A register bound for the temporaries of `e`.
fn exp_bound(e: &Exp) -> (r: Option<Reg>)
    ensures
        r matches Some(n) ==> exp_below(*e, n),
    decreases *e,
{
    match e {
        Exp::Const(_) => Some(0),
        Exp::Temp(t) => if *t < u32::MAX {
            Some(*t + 1)
        } else {
            None
        },
        Exp::BinOp(_, a, b) => {
            let (x, y) = (exp_bound(a)?, exp_bound(b)?);
            let m = max_reg(x, y);
            proof {
                lemma_exp_below_mono(**a, x, m);
                lemma_exp_below_mono(**b, y, m);
            }
            Some(m)
        },
        Exp::PtrEq(p, q) => {
            let (x, y) = (pexp_bound(p)?, pexp_bound(q)?);
            let m = max_reg(x, y);
            proof {
                lemma_pexp_below_mono(**p, x, m);
                lemma_pexp_below_mono(**q, y, m);
            }
            Some(m)
        },
        Exp::Load(a) => addr_bound(a),
    }
}

/// A register bound for the temporaries of `x`.
pub fn arg_bound(x: &Arg) -> (r: Option<Reg>)
    ensures
        r matches Some(n) ==> arg_below(*x, n),
{
    match x {
        Arg::Int(e) => exp_bound(e),
        Arg::Ptr(p) => pexp_bound(p),
    }
}

/// A register bound for the temporaries of `a`.
fn args_bound(a: &Args) -> (r: Option<Reg>)
    ensures
        r matches Some(n) ==> args_below(*a, n),
    decreases *a,
{
    match a {
        Args::Nil => Some(0),
        Args::Cons(x, rest) => {
            let (y, z) = (arg_bound(x)?, args_bound(rest)?);
            let m = max_reg(y, z);
            proof {
                lemma_arg_below_mono(*x, y, m);
                lemma_args_below_mono(**rest, z, m);
            }
            Some(m)
        },
    }
}

/// A register bound for the temporaries of `s`.
pub fn stm_bound(s: &Stm) -> (r: Option<Reg>)
    ensures
        r matches Some(n) ==> stm_below(*s, n),
    decreases *s,
{
    match s {
        Stm::Move(t, e) => {
            let x = exp_bound(e)?;
            if *t == u32::MAX {
                return None;
            }
            let m = max_reg(x, *t + 1);
            proof {
                lemma_exp_below_mono(*e, x, m);
            }
            Some(m)
        },
        Stm::PMove(x, p) => {
            let y = pexp_bound(p)?;
            if *x == u32::MAX {
                return None;
            }
            let m = max_reg(y, *x + 1);
            proof {
                lemma_pexp_below_mono(*p, y, m);
            }
            Some(m)
        },
        Stm::Store(a, v) => {
            let x = addr_bound(a)?;
            let y = match v {
                Arg::Int(e) => exp_bound(e)?,
                Arg::Ptr(p) => pexp_bound(p)?,
            };
            let m = max_reg(x, y);
            proof {
                lemma_addr_below_mono(*a, x, m);
                lemma_arg_below_mono(*v, y, m);
            }
            Some(m)
        },
        Stm::Seq(a, b) => {
            let (x, y) = (stm_bound(a)?, stm_bound(b)?);
            let m = max_reg(x, y);
            proof {
                lemma_stm_below_mono(**a, x, m);
                lemma_stm_below_mono(**b, y, m);
            }
            Some(m)
        },
        Stm::If(c, a, b) => {
            let (x, y, z) = (exp_bound(c)?, stm_bound(a)?, stm_bound(b)?);
            let m = max_reg(x, max_reg(y, z));
            proof {
                lemma_exp_below_mono(*c, x, m);
                lemma_stm_below_mono(**a, y, m);
                lemma_stm_below_mono(**b, z, m);
            }
            Some(m)
        },
        Stm::While(c, b) => {
            let (x, y) = (exp_bound(c)?, stm_bound(b)?);
            let m = max_reg(x, y);
            proof {
                lemma_exp_below_mono(*c, x, m);
                lemma_stm_below_mono(**b, y, m);
            }
            Some(m)
        },
        Stm::RtCall(d, _, a) | Stm::Call(d, _, a) => {
            let x = args_bound(a)?;
            let t = match d {
                Some(Dst::Int(t)) => *t,
                Some(Dst::Ptr(t)) => *t,
                None => 0,
            };
            if t == u32::MAX {
                return None;
            }
            let m = max_reg(x, t + 1);
            proof {
                lemma_args_below_mono(*a, x, m);
            }
            Some(m)
        },
        _ => Some(0),
    }
}

/// The compiled block of a straight-line program.
pub struct Block {
    pub instrs: Vec<Instr>,
    /// The program's temporaries are the registers below `base`.
    pub base: Reg,
}

/// Compile a straight-line program to one basic block.
pub fn compile_block(s: &Stm, mode: Mode) -> (r: Option<Block>)
    requires
        straight(*s),
    ensures
        r matches Some(b) ==> stm_code_ok(*s, b.instrs@, b.base, mode),
{
    let base = stm_bound(s)?;
    let instrs = compile_stm(s, base, mode)?;
    Some(Block { instrs, base })
}

/// **Correctness of the block.**  Let the statement be well-typed under
/// certificate `cert`, and let the machine start in a state that agrees
/// with the IR's under heap typing `ht`.  Then the block never has
/// undefined behaviour.  It ends in a state that agrees with the IR's end
/// state, for a heap typing that extends `ht`, or faults or exits as the
/// IR does, in the same world; or the runtime has no room for an object,
/// and the block ends with a prefix of the IR's events.
pub proof fn theorem_block_correct(
    s: Stm,
    b: Block,
    mode: Mode,
    cert: Cert,
    lits: nat,
    g: Seq<Ty>,
    ht: HeapTys,
    env: Env,
    st: LState,
    f: nat,
    fs: Seq<Fun>,
)
    requires
        stm_code_ok(s, b.instrs@, b.base, mode),
        stm_ok(s, cert, lits, g),
        agree(cert, lits, g, ht, env, st, b.base, mode.width),
    ensures
        ({
            let w = mode.width;
            let ir = exec(s, env, f, mode, fs);
            let ll = run(b.instrs@, st, w);
            &&& ll != LRes::UB
            &&& ll matches LRes::OutOfMemory(wd) ==> prefix(
                wd.events,
                events_of(ir),
            )
            &&& ir matches Outcome::Done(env2) ==> ll is OutOfMemory || (ll
                matches LRes::Ok(st2) && agree_grown(
                cert,
                lits,
                g,
                ht,
                env2,
                st2,
                b.base,
                w,
            ))
            &&& ir matches Outcome::Fault(x, wd) ==> ll is OutOfMemory || ll
                == LRes::Fault(x, wd)
            &&& ir matches Outcome::Exit(c, wd) ==> ll is OutOfMemory || ll
                == LRes::Exit(c, wd)
        }),
{
    assert(stm_code_ok_at(
        s, b.instrs@, b.base, mode, cert, lits, g, ht, env, st, f, fs,
    ));
}

} // verus!
