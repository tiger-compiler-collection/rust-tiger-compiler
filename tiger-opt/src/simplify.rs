// SPDX-License-Identifier: LicenseRef-MITNC-1.0

//! Expression simplification.  Each rewrite rule has the contract `rule_ok`,
//! and `simplify_stm` applies the rules bottom-up.

use crate::ir::*;
#[allow(unused_imports)] // used only in specifications and proofs
use crate::refine::*;
use crate::sem::*;
#[allow(unused_imports)] // used only in specifications and proofs
use crate::shape::*;
#[allow(unused_imports)] // used only in specifications and proofs
use crate::wf::*;
use alloc::boxed::Box;
#[allow(unused_imports)] // used only in specifications and proofs
use vstd::arithmetic::div_mod::*;
use vstd::prelude::*;

verus! {

/// Contract shared by every rewrite rule: when it fires, its result
/// evaluates like the input, is no larger, and keeps the types.
pub open spec fn rule_ok(
    op: BinOp,
    a: Exp,
    b: Exp,
    r: Option<Exp>,
    mode: Mode,
) -> bool {
    r matches Some(e) ==> {
        &&& exp_equiv(mk_bin(op, a, b), e, mode)
        &&& size_e(e) <= size_e(mk_bin(op, a, b))
        &&& keeps_exp(mk_bin(op, a, b), e)
    }
}

pub open spec fn is_rel(op: BinOp) -> bool {
    matches!(op, BinOp::Lt | BinOp::Le | BinOp::Eq | BinOp::Ne)
}

pub open spec fn is_const(e: Exp, c: int) -> bool {
    e matches Exp::Const(x) && x as int == c
}

// ----- arithmetic lemmas --------------------------------------------------

proof fn lemma_small_consts(w: Width)
    ensures
        wrap(0, w) == 0,
        wrap(1, w) == 1,
{
    lemma_wrap_id(0, w);
    lemma_wrap_id(1, w);
}

/// `wrap(wrap(u) + v) == wrap(u + v)`: wrapping addition reassociates.
proof fn lemma_wrap_add(u: int, v: int, w: Width)
    ensures
        wrap(wrap(u, w) + v, w) == wrap(u + v, w),
{
    lemma_add_mod_noop_right(v, u - min_int(w), modulus(w));
    assert(v + (u - min_int(w)) == (u + v) - min_int(w));
    assert(wrap(u, w) + v - min_int(w) == v + ((u - min_int(w)) % modulus(w)));
}

proof fn lemma_mul_bound(a: int, b: int)
    requires
        -0x8000_0000_0000_0000 <= a <= 0x7fff_ffff_ffff_ffff,
        -0x8000_0000_0000_0000 <= b <= 0x7fff_ffff_ffff_ffff,
    ensures
        -0x4000_0000_0000_0000_0000_0000_0000_0000 <= a * b
            <= 0x4000_0000_0000_0000_0000_0000_0000_0000,
{
    let m: int = 0x8000_0000_0000_0000;
    assert(abs(a) <= m && abs(b) <= m);
    assert(abs(a) * abs(b) <= m * m) by (nonlinear_arith)
        requires
            0 <= abs(a) <= m,
            0 <= abs(b) <= m,
    ;
    assert(abs(a * b) == abs(a) * abs(b)) by (nonlinear_arith);
}

proof fn lemma_trunc_div_one(x: int)
    ensures
        trunc_div(x, 1) == x,
{
    lemma_div_by_multiple(abs(x), 1);
}

// ----- constant folding ---------------------------------------------------

fn fits_wide(v: i128, w: Width) -> (r: bool)
    ensures
        r == in_range(v as int, w),
{
    match w {
        Width::W32 => (-0x8000_0000..=0x7fff_ffff).contains(&v),
        Width::W64 => {
            (-0x8000_0000_0000_0000..=0x7fff_ffff_ffff_ffff).contains(&v)
        },
    }
}

/// Evaluate `a op b` at compile time; `None` if the result faults or is out
/// of range (then the node is left alone).
pub fn try_fold(op: BinOp, a: i64, b: i64, mode: Mode) -> (r: Option<i64>)
    ensures
        r matches Some(v)
            ==> eval_binop(op, a as int, b as int, mode) == Ev::Val(v as int),
{
    let (a, b) = (a as i128, b as i128);
    let wide: i128 = match op {
        BinOp::Add => a + b,
        BinOp::Sub => a - b,
        BinOp::Mul => {
            proof {
                lemma_mul_bound(a as int, b as int);
            }
            a * b
        },
        BinOp::Div => {
            if b == 0 {
                return None;
            }
            let ua: u128 = if a < 0 { (-a) as u128 } else { a as u128 };
            let ub: u128 = if b < 0 { (-b) as u128 } else { b as u128 };
            let q = (ua / ub) as i128;
            if (a < 0) == (b < 0) { q } else { -q }
        },
        BinOp::Lt => (a < b) as i128,
        BinOp::Le => (a <= b) as i128,
        BinOp::Eq => (a == b) as i128,
        BinOp::Ne => (a != b) as i128,
    };
    if fits_wide(wide, mode.width) {
        Some(wide as i64)
    } else {
        None
    }
}

proof fn lemma_fold(op: BinOp, x: i64, y: i64, v: i64, mode: Mode)
    requires
        in_range(x as int, mode.width),
        in_range(y as int, mode.width),
        eval_binop(op, x as int, y as int, mode) == Ev::Val(v as int),
        in_range(v as int, mode.width),
    ensures
        exp_equiv(
            mk_bin(op, Exp::Const(x), Exp::Const(y)),
            Exp::Const(v),
            mode,
        ),
{
    reveal_with_fuel(eval, 2);
    lemma_wrap_id(x as int, mode.width);
    lemma_wrap_id(y as int, mode.width);
    lemma_wrap_id(v as int, mode.width);
}

#[allow(clippy::collapsible_if)] // Verus has no `let` in conditions
pub fn rule_fold(op: BinOp, a: &Exp, b: &Exp, mode: Mode) -> (r: Option<Exp>)
    ensures
        rule_ok(op, *a, *b, r, mode),
{
    if let Exp::Const(x) = a {
        if let Exp::Const(y) = b {
            if fits(*x, mode.width) && fits(*y, mode.width) {
                if let Some(v) = try_fold(op, *x, *y, mode) {
                    if fits(v, mode.width) {
                        proof {
                            lemma_fold(op, *x, *y, v, mode);
                            lemma_keeps_exp_const(mk_bin(op, *a, *b), v);
                        }
                        return Some(Exp::Const(v));
                    }
                }
            }
        }
    }
    None
}

// ----- algebraic identities -------------------------------------------------

/// `x + 0`, `x - 0`, `x * 1`, `x / 1` evaluate like `x`, faults included.
proof fn lemma_unit_right(op: BinOp, a: Exp, b: Exp, mode: Mode)
    requires
        (op == BinOp::Add && is_const(b, 0))
            || (op == BinOp::Sub && is_const(b, 0))
            || (op == BinOp::Mul && is_const(b, 1))
            || (op == BinOp::Div && is_const(b, 1)),
    ensures
        exp_equiv(mk_bin(op, a, b), a, mode),
{
    reveal_with_fuel(eval, 3);
    lemma_small_consts(mode.width);
    assert forall|env: Env| #[trigger] eval(a, env, mode)
        == eval(mk_bin(op, a, b), env, mode) by {
        lemma_eval_in_range(a, env, mode);
        if let Ev::Val(x) = eval(a, env, mode) {
            lemma_trunc_div_one(x);
        }
    }
}

/// `0 + x`, `1 * x` evaluate like `x`.
proof fn lemma_unit_left(op: BinOp, a: Exp, b: Exp, mode: Mode)
    requires
        (op == BinOp::Add && is_const(a, 0))
            || (op == BinOp::Mul && is_const(a, 1)),
    ensures
        exp_equiv(mk_bin(op, a, b), b, mode),
{
    reveal_with_fuel(eval, 3);
    lemma_small_consts(mode.width);
    assert forall|env: Env| #[trigger] eval(b, env, mode)
        == eval(mk_bin(op, a, b), env, mode) by {
        lemma_eval_in_range(b, env, mode);
    }
}

/// `x * 0`, `0 * x`, `x - x` are `0` -- if `x` cannot fault.
proof fn lemma_zero(op: BinOp, a: Exp, b: Exp, mode: Mode)
    requires
        (op == BinOp::Mul && (is_const(a, 0) || is_const(b, 0)))
            || (op == BinOp::Sub && a == b),
        total(a, mode),
        total(b, mode),
    ensures
        exp_equiv(mk_bin(op, a, b), Exp::Const(0), mode),
{
    lemma_small_consts(mode.width);
    assert(in_range(0, mode.width));
    assert forall|env: Env| #[trigger]
        eval(Exp::Const(0), env, mode) == eval(mk_bin(op, a, b), env, mode) by {
        lemma_total_val(a, env, mode);
        lemma_total_val(b, env, mode);
        let x = eval(a, env, mode)->Val_0;
        let y = eval(b, env, mode)->Val_0;
        if is_const(a, 0) {
            assert(x == 0);
        } else if is_const(b, 0) {
            assert(y == 0);
        }
        if op == BinOp::Mul {
            assert(x * y == 0) by (nonlinear_arith)
                requires
                    x == 0 || y == 0,
            ;
        } else {
            assert(x == y);
        }
        assert(eval(mk_bin(op, a, b), env, mode) == eval_binop(op, x, y, mode));
    }
}

/// `x rel x` is a constant -- if `x` cannot fault.
proof fn lemma_rel_self(op: BinOp, a: Exp, mode: Mode, v: i64)
    requires
        is_rel(op),
        total(a, mode),
        v as int == bool_val(op == BinOp::Le || op == BinOp::Eq),
    ensures
        exp_equiv(mk_bin(op, a, a), Exp::Const(v), mode),
{
    lemma_small_consts(mode.width);
    assert forall|env: Env| #[trigger]
        eval(Exp::Const(v), env, mode) == eval(mk_bin(op, a, a), env, mode) by {
        lemma_total_val(a, env, mode);
    }
}

pub fn rule_identity(
    op: BinOp,
    a: &Exp,
    b: &Exp,
    mode: Mode,
) -> (r: Option<Exp>)
    ensures
        rule_ok(op, *a, *b, r, mode),
{
    let b_zero = matches!(b, Exp::Const(0));
    let b_one = matches!(b, Exp::Const(1));
    let a_zero = matches!(a, Exp::Const(0));
    let a_one = matches!(a, Exp::Const(1));
    let (add, sub, mul, div) = (
        matches!(op, BinOp::Add),
        matches!(op, BinOp::Sub),
        matches!(op, BinOp::Mul),
        matches!(op, BinOp::Div),
    );
    let rel = matches!(op, BinOp::Lt | BinOp::Le | BinOp::Eq | BinOp::Ne);
    if ((add || sub) && b_zero) || ((mul || div) && b_one) {
        // x + 0, x - 0, x * 1, x / 1
        proof {
            lemma_unit_right(op, *a, *b, mode);
            lemma_keeps_exp_operands(op, *a, *b);
        }
        Some(copy_exp(a))
    } else if (add && a_zero) || (mul && a_one) {
        // 0 + x, 1 * x
        proof {
            lemma_unit_left(op, *a, *b, mode);
            lemma_keeps_exp_operands(op, *a, *b);
        }
        Some(copy_exp(b))
    } else if mul
        && (a_zero || b_zero)
        && is_total(a, mode)
        && is_total(b, mode)
    {
        // x * 0, 0 * x
        proof {
            lemma_zero(op, *a, *b, mode);
            lemma_keeps_exp_const(mk_bin(op, *a, *b), 0);
        }
        Some(Exp::Const(0))
    } else if (sub || rel) && exp_eq(a, b) && is_total(a, mode) {
        if sub {
            // x - x
            proof {
                lemma_zero(op, *a, *b, mode);
                lemma_keeps_exp_const(mk_bin(op, *a, *b), 0);
            }
            Some(Exp::Const(0))
        } else {
            // x rel x
            let v: i64 =
                if matches!(op, BinOp::Le | BinOp::Eq) { 1 } else { 0 };
            proof {
                lemma_rel_self(op, *a, mode, v);
                lemma_keeps_exp_const(mk_bin(op, *a, *b), v);
            }
            Some(Exp::Const(v))
        }
    } else {
        None
    }
}

// ----- reassociation (wrapping only) ----------------------------------------

proof fn lemma_reassoc_size(x: Exp, c1: i64, c2: i64, c: i64)
    ensures
        size_e(mk_bin(BinOp::Add, x, Exp::Const(c))) < size_e(
            mk_bin(
                BinOp::Add,
                mk_bin(BinOp::Add, x, Exp::Const(c1)),
                Exp::Const(c2),
            ),
        ),
{
    reveal_with_fuel(size_e, 3);
}

/// `(x + c1) + c2  ->  x + (c1 + c2)`.  With trapping overflow this could
/// remove a fault (`(MAX + 1) + -1`), so it requires wrapping.
proof fn lemma_reassoc(x: Exp, c1: i64, c2: i64, c: i64, mode: Mode)
    requires
        mode.overflow == Overflow::Wrap,
        in_range(c1 as int, mode.width),
        in_range(c2 as int, mode.width),
        in_range(c as int, mode.width),
        c as int == c1 as int + c2 as int,
    ensures
        exp_equiv(
            mk_bin(
                BinOp::Add,
                mk_bin(BinOp::Add, x, Exp::Const(c1)),
                Exp::Const(c2),
            ),
            mk_bin(BinOp::Add, x, Exp::Const(c)),
            mode,
        ),
        size_e(mk_bin(BinOp::Add, x, Exp::Const(c))) < size_e(
            mk_bin(
                BinOp::Add,
                mk_bin(BinOp::Add, x, Exp::Const(c1)),
                Exp::Const(c2),
            ),
        ),
{
    lemma_reassoc_size(x, c1, c2, c);
    let w = mode.width;
    lemma_wrap_id(c1 as int, w);
    lemma_wrap_id(c2 as int, w);
    lemma_wrap_id(c as int, w);
    let k1 = Exp::Const(c1);
    let k2 = Exp::Const(c2);
    let k = Exp::Const(c);
    let inner = mk_bin(BinOp::Add, x, k1);
    let orig = mk_bin(BinOp::Add, inner, k2);
    let new = mk_bin(BinOp::Add, x, k);
    assert forall|env: Env| #[trigger] eval(new, env, mode)
        == eval(orig, env, mode) by {
        assert(eval(k1, env, mode) == Ev::Val(c1 as int));
        assert(eval(k2, env, mode) == Ev::Val(c2 as int));
        assert(eval(k, env, mode) == Ev::Val(c as int));
        match eval(x, env, mode) {
            Ev::Err(e) => {
                assert(eval(inner, env, mode) == Ev::Err(e));
            },
            Ev::Val(v) => {
                let u = wrap(v + c1, w);
                lemma_finish_wrap(v + c1, mode);
                assert(eval(inner, env, mode) == Ev::Val(u));
                lemma_finish_wrap(u + c2, mode);
                lemma_finish_wrap(v + c, mode);
                lemma_wrap_add(v + c1, c2 as int, w);
                assert(eval(orig, env, mode) == Ev::Val(wrap(u + c2, w)));
                assert(eval(new, env, mode) == Ev::Val(wrap(v + c, w)));
            },
        }
    }
}

#[allow(clippy::collapsible_if)] // Verus has no `let` in conditions
pub fn rule_reassoc(op: BinOp, a: &Exp, b: &Exp, mode: Mode) -> (r: Option<Exp>)
    ensures
        rule_ok(op, *a, *b, r, mode),
{
    if !matches!(mode.overflow, Overflow::Wrap) {
        return None;
    }
    if let (BinOp::Add, Exp::BinOp(BinOp::Add, x, c1), Exp::Const(c2)) = (
        op,
        a,
        b,
    ) {
        if let Exp::Const(c1) = &**c1 {
            let c = (*c1 as i128) + (*c2 as i128);
            if fits(*c1, mode.width)
                && fits(*c2, mode.width)
                && fits_wide(c, mode.width)
            {
                let c = c as i64;
                proof {
                    lemma_reassoc(**x, *c1, *c2, c, mode);
                    lemma_keeps_exp_reassoc(**x, *c1, *c2, c);
                    assert(*a == mk_bin(BinOp::Add, **x, Exp::Const(*c1)));
                }
                return Some(
                    Exp::BinOp(
                        BinOp::Add,
                        Box::new(copy_exp(x)),
                        Box::new(Exp::Const(c)),
                    ),
                );
            }
        }
    }
    None
}

// ----- the engine -----------------------------------------------------------

/// Rewrite one node whose operands are already simplified, using the first
/// rule that fires.
pub fn rewrite_binop(op: BinOp, a: Exp, b: Exp, mode: Mode) -> (r: Exp)
    ensures
        exp_equiv(mk_bin(op, a, b), r, mode),
        size_e(r) <= size_e(mk_bin(op, a, b)),
        keeps_exp(mk_bin(op, a, b), r),
{
    let mut res = rule_fold(op, &a, &b, mode);
    if res.is_none() {
        res = rule_identity(op, &a, &b, mode);
    }
    if res.is_none() {
        res = rule_reassoc(op, &a, &b, mode);
    }
    match res {
        Some(e) => e,
        None => {
            proof {
                lemma_exp_equiv_refl(mk_bin(op, a, b), mode);
            }
            Exp::BinOp(op, Box::new(a), Box::new(b))
        },
    }
}

pub fn simplify_exp(e: Exp, mode: Mode) -> (r: Exp)
    ensures
        exp_equiv(e, r, mode),
        size_e(r) <= size_e(e),
        keeps_exp(e, r),
    decreases e,
{
    match e {
        Exp::BinOp(op, a, b) => {
            let ghost (a0, b0) = (*a, *b);
            let a2 = simplify_exp(*a, mode);
            let b2 = simplify_exp(*b, mode);
            let ghost mid = mk_bin(op, a2, b2);
            let r = rewrite_binop(op, a2, b2, mode);
            proof {
                lemma_exp_equiv_bin(op, a0, a2, b0, b2, mode);
                lemma_exp_equiv_trans(mk_bin(op, a0, b0), mid, r, mode);
                lemma_keeps_exp_bin(op, a0, a2, b0, b2);
                lemma_keeps_exp_trans(mk_bin(op, a0, b0), mid, r);
            }
            r
        },
        Exp::Load(a) => {
            let ghost a0 = *a;
            let a2 = simplify_addr(*a, mode);
            proof {
                lemma_exp_equiv_load(a0, a2, mode);
                lemma_keeps_exp_load(a0, a2);
            }
            Exp::Load(Box::new(a2))
        },
        Exp::PtrEq(p, q) => {
            let ghost (p0, q0) = (*p, *q);
            let p2 = simplify_pexp(*p, mode);
            let q2 = simplify_pexp(*q, mode);
            proof {
                lemma_exp_equiv_ptr_eq(p0, p2, q0, q2, mode);
                lemma_keeps_exp_ptr_eq(p0, p2, q0, q2);
            }
            Exp::PtrEq(Box::new(p2), Box::new(q2))
        },
        other => other,
    }
}

/// Simplify the integer expressions inside a pointer expression (the
/// indices of its loads).
pub fn simplify_pexp(p: PExp, mode: Mode) -> (r: PExp)
    ensures
        pexp_equiv(p, r, mode),
        size_p(r) <= size_p(p),
        keeps_pexp(p, r),
    decreases p,
{
    match p {
        PExp::Load(a) => {
            let ghost a0 = *a;
            let a2 = simplify_addr(*a, mode);
            proof {
                lemma_pexp_equiv_load(a0, a2, mode);
                lemma_keeps_pexp_load(a0, a2);
            }
            PExp::Load(Box::new(a2))
        },
        other => other,
    }
}

pub fn simplify_addr(a: Addr, mode: Mode) -> (r: Addr)
    ensures
        addr_equiv(a, r, mode),
        size_a(r) <= size_a(a),
        keeps_addr(a, r),
    decreases a,
{
    match a {
        Addr::Field(p, k) => {
            let ghost p0 = p;
            let p2 = simplify_pexp(p, mode);
            proof {
                lemma_addr_equiv_field(p0, p2, k, mode);
                lemma_keeps_addr_field(p0, p2, k);
            }
            Addr::Field(p2, k)
        },
        Addr::Elem(p, i) => {
            let ghost (p0, i0) = (p, i);
            let p2 = simplify_pexp(p, mode);
            let i2 = simplify_exp(i, mode);
            proof {
                lemma_addr_equiv_elem(p0, p2, i0, i2, mode);
                lemma_keeps_addr_elem(p0, p2, i0, i2);
            }
            Addr::Elem(p2, i2)
        },
    }
}

pub fn simplify_arg(a: Arg, mode: Mode) -> (r: Arg)
    ensures
        arg_equiv(a, r, mode),
        size_arg(r) <= size_arg(a),
        arg_sort(r) == arg_sort(a),
        keeps_arg(a, r),
{
    match a {
        Arg::Int(e) => {
            let ghost e0 = e;
            let e2 = simplify_exp(e, mode);
            proof {
                lemma_arg_equiv_int(e0, e2, mode);
                lemma_keeps_arg_int(e0, e2);
            }
            Arg::Int(e2)
        },
        Arg::Ptr(p) => {
            let ghost p0 = p;
            let p2 = simplify_pexp(p, mode);
            proof {
                lemma_arg_equiv_ptr(p0, p2, mode);
                lemma_keeps_arg_ptr(p0, p2);
            }
            Arg::Ptr(p2)
        },
    }
}

pub fn simplify_args(a: Args, mode: Mode) -> (r: Args)
    ensures
        args_equiv(a, r, mode),
        size_args(r) <= size_args(a),
        arg_sorts(r) == arg_sorts(a),
        keeps_args(a, r),
    decreases a,
{
    match a {
        Args::Nil => Args::Nil,
        Args::Cons(x, rest) => {
            let ghost (x0, r0) = (x, *rest);
            let x2 = simplify_arg(x, mode);
            let r2 = simplify_args(*rest, mode);
            proof {
                lemma_args_equiv_cons(x0, x2, r0, r2, mode);
                lemma_keeps_args_cons(x0, x2, r0, r2);
            }
            Args::Cons(x2, Box::new(r2))
        },
    }
}

pub fn simplify_stm(s: Stm, mode: Mode) -> (r: Stm)
    ensures
        lockstep(s, r, mode),
        size(r) <= size(s),
        keeps_wf(s, r),
        keeps_shapes(s, r),
    decreases s,
{
    match s {
        Stm::Nop => Stm::Nop,
        Stm::Break(n) => Stm::Break(n),
        Stm::Call(d, k, a) => {
            let ghost a0 = a;
            let a2 = simplify_args(a, mode);
            proof {
                lemma_lockstep_call(d, k, a0, a2, mode);
                lemma_keeps_call(d, k, a0, a2);
                lemma_keeps_shapes_call(d, k, a0, a2);
            }
            Stm::Call(d, k, a2)
        },
        Stm::RtCall(d, f, a) => {
            let ghost a0 = a;
            let a2 = simplify_args(a, mode);
            proof {
                lemma_lockstep_rtcall(d, f, a0, a2, mode);
                lemma_keeps_rtcall(d, f, a0, a2);
                lemma_keeps_shapes_rtcall(d, f, a0, a2);
            }
            Stm::RtCall(d, f, a2)
        },
        Stm::Move(t, e) => {
            let ghost e0 = e;
            let e2 = simplify_exp(e, mode);
            proof {
                lemma_lockstep_move(t, e0, e2, mode);
                lemma_keeps_shapes_move(t, e0, e2);
            }
            Stm::Move(t, e2)
        },
        Stm::PMove(t, p) => {
            let ghost p0 = p;
            let p2 = simplify_pexp(p, mode);
            proof {
                lemma_lockstep_pmove(t, p0, p2, mode);
                lemma_keeps_shapes_pmove(t, p0, p2);
            }
            Stm::PMove(t, p2)
        },
        Stm::Store(a, v) => {
            let ghost (a0, v0) = (a, v);
            let a2 = simplify_addr(a, mode);
            let v2 = simplify_arg(v, mode);
            proof {
                lemma_lockstep_store(a0, a2, v0, v2, mode);
                lemma_keeps_shapes_store(a0, a2, v0, v2);
            }
            Stm::Store(a2, v2)
        },
        Stm::Seq(a, b) => {
            let ghost (a0, b0) = (*a, *b);
            let a2 = simplify_stm(*a, mode);
            let b2 = simplify_stm(*b, mode);
            proof {
                lemma_lockstep_seq(a0, a2, b0, b2, mode);
                lemma_keeps_seq(a0, a2, b0, b2);
                lemma_keeps_shapes_seq(a0, a2, b0, b2);
            }
            Stm::Seq(Box::new(a2), Box::new(b2))
        },
        Stm::If(c, a, b) => {
            let ghost (c0, a0, b0) = (c, *a, *b);
            let c2 = simplify_exp(c, mode);
            let a2 = simplify_stm(*a, mode);
            let b2 = simplify_stm(*b, mode);
            proof {
                lemma_lockstep_if(c0, c2, a0, a2, b0, b2, mode);
                lemma_keeps_if(c0, c2, a0, a2, b0, b2);
                lemma_keeps_shapes_if(c0, c2, a0, a2, b0, b2);
            }
            Stm::If(c2, Box::new(a2), Box::new(b2))
        },
        Stm::While(c, b) => {
            let ghost (c0, b0) = (c, *b);
            let c2 = simplify_exp(c, mode);
            let b2 = simplify_stm(*b, mode);
            proof {
                lemma_lockstep_while(c0, c2, b0, b2, mode);
                lemma_keeps_while(c0, c2, b0, b2);
                lemma_keeps_shapes_while(c0, c2, b0, b2);
            }
            Stm::While(c2, Box::new(b2))
        },
    }
}

} // verus!
