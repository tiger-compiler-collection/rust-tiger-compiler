//! The interface between the Tiger AST (`tiger-ast`) and the IR: what
//! lowering builds for each construct.
//!
//! | AST (`Expr`)                           | IR                              |
//! |----------------------------------------|---------------------------------|
//! | `Int(c)`                               | `Const(c)`                      |
//! | `Str(s)`                               | `PExp::Str(k)`, `s` the `k`-th  |
//! |                                        | literal of the program          |
//! | `Nil`                                  | `PExp::Nil`                     |
//! | `Op` with `+ - * /` and `< <= = <>`    | `BinOp`                         |
//! | on integers                            |                                 |
//! | `Op` with `>` and `>=` on integers     | `gt`, `ge`                      |
//! | `Op` with `=` and `<>` on records and  | `PtrEq`, `ptr_ne`               |
//! | arrays (and `nil`)                     |                                 |
//! | `Op` with `=` and `<>` on strings      | `RtCall` of `Lib::StringEq`,    |
//! |                                        | then the result, or `== 0`      |
//! | `Op` with `< <= > >=` on strings       | `RtCall` of `Lib::StringCmp`,   |
//! |                                        | then the result compared with 0 |
//! | `Var`, `Assign` of a variable that     | `Temp`, `Move` (integers);      |
//! | does not escape                        | `PExp::Temp`, `PMove` (others)  |
//! | `Var` and `Assign` of `r.f`            | `Load`, `Store` of `Field(r, k)`|
//! |                                        | with `f` the `k`-th field       |
//! | `Var` and `Assign` of `a[i]`           | `Load`, `Store` of `Elem(a, i)` |
//! | `Record`                               | `RtCall` of `Alloc::Record` on  |
//! |                                        | the field values                |
//! | `Array`                                | `RtCall` of `Alloc::Array` or   |
//! |                                        | `Alloc::ArrayPtr`               |
//! | `Seq`                                  | `Seq`                           |
//! | `If` (also `&` and `|`, which the      | `If`, assigning a result        |
//! | parser rewrites)                       | temporary if it has a value     |
//! | `While`                                | `While`, or `while_pre`         |
//! | `For`                                  | `for_loop`                      |
//! | `Break`                                | `Break(n)`                      |
//! | `Call` of a Tiger function             | `Call`, into a temporary        |
//! | `Call` of a library function           | `RtCall` of `Sys` or `Lib`      |
//! | `Let` with function declarations       | functions of the `Prog`         |
//!
//! Lowering evaluates the operands of an operator and the arguments of a
//! call from left to right, before the operation.  The same applies to the
//! fields of a record, and to the size and initial value of an array.
//!
//! In `Break(n)`, `n` is the number of IR loops between the `break` and the
//! IR loop of its Tiger loop.  A `while` test with statements adds one IR
//! loop.
//!
//! The program passes `wf::check_prog`.  It also passes `shape::check_shapes`
//! against the certificate that lowering gives beside it.  Nested functions
//! use frame records and static links, which are the job of lowering.
//!
//! This module also builds the constructs that have no IR node (`mk_gt`,
//! `mk_while_pre`, `mk_for`, and others).  A lemma gives the meaning of each.

use crate::ir::*;
#[allow(unused_imports)] // used only in specifications and proofs
use crate::refine::*;
#[allow(unused_imports)] // used only in specifications and proofs
use crate::sem::*;
use alloc::boxed::Box;
use vstd::prelude::*;

verus! {

// ===== comparisons ======================================================

/// `a > b`: `(a <= b) == 0`.  The operands keep their order, because a swap
/// can change which fault comes first.
pub open spec fn gt(a: Exp, b: Exp) -> Exp {
    mk_bin(BinOp::Eq, mk_bin(BinOp::Le, a, b), Exp::Const(0))
}

/// `a >= b`: `(a < b) == 0`.
pub open spec fn ge(a: Exp, b: Exp) -> Exp {
    mk_bin(BinOp::Eq, mk_bin(BinOp::Lt, a, b), Exp::Const(0))
}

/// `a > b` evaluates `a`, then `b`, and compares.
pub proof fn lemma_gt(a: Exp, b: Exp, env: Env, mode: Mode)
    ensures
        eval(gt(a, b), env, mode) == match eval(a, env, mode) {
            Ev::Err(f) => Ev::Err(f),
            Ev::Val(x) => match eval(b, env, mode) {
                Ev::Err(f) => Ev::Err(f),
                Ev::Val(y) => Ev::Val(bool_val(x > y)),
            },
        },
{
    reveal_with_fuel(eval, 2);
    lemma_wrap_id(0, mode.width);
}

/// `a >= b` evaluates `a`, then `b`, and compares.
pub proof fn lemma_ge(a: Exp, b: Exp, env: Env, mode: Mode)
    ensures
        eval(ge(a, b), env, mode) == match eval(a, env, mode) {
            Ev::Err(f) => Ev::Err(f),
            Ev::Val(x) => match eval(b, env, mode) {
                Ev::Err(f) => Ev::Err(f),
                Ev::Val(y) => Ev::Val(bool_val(x >= y)),
            },
        },
{
    reveal_with_fuel(eval, 2);
    lemma_wrap_id(0, mode.width);
}

pub fn mk_gt(a: Exp, b: Exp) -> (r: Exp)
    ensures
        r == gt(a, b),
{
    Exp::BinOp(
        BinOp::Eq,
        Box::new(Exp::BinOp(BinOp::Le, Box::new(a), Box::new(b))),
        Box::new(Exp::Const(0)),
    )
}

pub fn mk_ge(a: Exp, b: Exp) -> (r: Exp)
    ensures
        r == ge(a, b),
{
    Exp::BinOp(
        BinOp::Eq,
        Box::new(Exp::BinOp(BinOp::Lt, Box::new(a), Box::new(b))),
        Box::new(Exp::Const(0)),
    )
}

/// `p <> q` on records and arrays.
pub open spec fn ptr_ne(p: PExp, q: PExp) -> Exp {
    mk_bin(BinOp::Eq, Exp::PtrEq(Box::new(p), Box::new(q)), Exp::Const(0))
}

/// `p <> q` evaluates `p`, then `q`, and compares the pointers.
pub proof fn lemma_ptr_ne(p: PExp, q: PExp, env: Env, mode: Mode)
    ensures
        eval(ptr_ne(p, q), env, mode) == match peval(p, env, mode) {
            PEv::Err(f) => Ev::Err(f),
            PEv::Val(x) => match peval(q, env, mode) {
                PEv::Err(f) => Ev::Err(f),
                PEv::Val(y) => Ev::Val(bool_val(x != y)),
            },
        },
{
    reveal_with_fuel(eval, 2);
    lemma_wrap_id(0, mode.width);
}

pub fn mk_ptr_ne(p: PExp, q: PExp) -> (r: Exp)
    ensures
        r == ptr_ne(p, q),
{
    Exp::BinOp(
        BinOp::Eq,
        Box::new(Exp::PtrEq(Box::new(p), Box::new(q))),
        Box::new(Exp::Const(0)),
    )
}

// ===== loops ============================================================

/// How a loop ends when its body does not finish normally: `Break(0, ·)`
/// ends the loop, a deeper `Break` leaves with one level fewer, and a fault
/// or timeout ends everything.
pub open spec fn exit_loop(o: Outcome) -> Outcome {
    match o {
        Outcome::Break(n, env) => if n == 0 {
            Outcome::Done(env)
        } else {
            Outcome::Break((n - 1) as nat, env)
        },
        o => o,
    }
}

// ----- while with statements in the condition ---------------------------

/// `while c do body`, when `c` needs the statements `pre`:
/// `while 1 do (pre; if c then body else Break(0))`.
pub open spec fn while_pre(pre: Stm, c: Exp, body: Stm) -> Stm {
    Stm::While(
        Exp::Const(1),
        Box::new(
            Stm::Seq(
                Box::new(pre),
                Box::new(Stm::If(c, Box::new(body), Box::new(Stm::Break(0)))),
            ),
        ),
    )
}

/// Tiger's `while (pre; c) do body`, run directly.  Each iteration uses
/// one unit of fuel, runs `pre`, ends the loop if `c` is `0`, and
/// otherwise runs `body`.  A `break` in `body` ends the loop; one in `pre`
/// belongs to an enclosing loop, so `pre` leaves by `Break(n + 1, ·)` and
/// the loop by `Break(n, ·)`.
pub open spec fn tiger_while(
    pre: Stm,
    c: Exp,
    body: Stm,
    env: Env,
    fuel: nat,
    mode: Mode,
    fs: Seq<Fun>,
) -> Outcome
    decreases fuel,
{
    if fuel == 0 {
        Outcome::Timeout(env.world)
    } else {
        let g = (fuel - 1) as nat;
        match exec(pre, env, g, mode, fs) {
            Outcome::Done(env1) => match eval(c, env1, mode) {
                Ev::Err(f) => Outcome::Fault(f, env1.world),
                Ev::Val(v) => if v == 0 {
                    Outcome::Done(env1)
                } else {
                    match exec(body, env1, g, mode, fs) {
                        Outcome::Done(env2) =>
                            tiger_while(pre, c, body, env2, g, mode, fs),
                        o => exit_loop(o),
                    }
                },
            },
            o => exit_loop(o),
        }
    }
}

/// `while_pre` runs exactly as Tiger's `while`.
pub proof fn lemma_while_pre(
    pre: Stm,
    c: Exp,
    body: Stm,
    env: Env,
    fuel: nat,
    mode: Mode,
    fs: Seq<Fun>,
)
    ensures
        exec(while_pre(pre, c, body), env, fuel, mode, fs)
            == tiger_while(pre, c, body, env, fuel, mode, fs),
    decreases fuel,
{
    let w = while_pre(pre, c, body);
    let test = Stm::If(c, Box::new(body), Box::new(Stm::Break(0)));
    lemma_wrap_id(1, mode.width);
    if fuel > 0 {
        let g = (fuel - 1) as nat;
        // { the loop runs `pre; test` with fuel `g` }
        assert(exec(Stm::Seq(Box::new(pre), Box::new(test)), env, g, mode, fs)
            == match exec(pre, env, g, mode, fs) {
            Outcome::Done(env1) => exec(test, env1, g, mode, fs),
            o => o,
        });
        if let Outcome::Done(env1) = exec(pre, env, g, mode, fs) {
            if let Ev::Val(v) = eval(c, env1, mode) {
                if v == 0 {
                    // { `Break(0)` ends the loop in `env1` }
                    assert(
                        exec(Stm::Break(0), env1, g, mode, fs)
                            == Outcome::Break(0, env1)
                    );
                    assert(
                        exec(test, env1, g, mode, fs) == Outcome::Break(0, env1)
                    );
                } else if let Outcome::Done(env2) = exec(
                    body,
                    env1,
                    g,
                    mode,
                    fs,
                ) {
                    // { the next iteration starts in `env2` }
                    lemma_while_pre(pre, c, body, env2, g, mode, fs);
                }
            }
        }
    }
}

/// A `while` whose condition needs no statements may stay a `While`: it is
/// equivalent to `while_pre` with `pre = Nop`, which uses one more unit of
/// fuel, for the final test.
pub proof fn lemma_while_no_pre(c: Exp, body: Stm, mode: Mode)
    ensures
        equiv(
            Stm::While(c, Box::new(body)),
            while_pre(Stm::Nop, c, body),
            mode,
        ),
{
    let p = Stm::While(c, Box::new(body));
    let q = while_pre(Stm::Nop, c, body);
    assert forall|fs: Seq<Fun>, env: Env, f: nat|
        #![trigger exec(p, env, f, mode, fs)]
        exists|f2: nat| #[trigger] approx(
            exec(p, env, f, mode, fs),
            exec(q, env, f2, mode, fs),
        ) by {
        lemma_no_pre_fwd(c, body, env, f, mode, fs);
    }
    intro_matches(p, q, mode);
    assert forall|fs: Seq<Fun>, env: Env, f: nat|
        #![trigger exec(q, env, f, mode, fs)]
        exists|f2: nat| #[trigger] approx(
            exec(q, env, f, mode, fs),
            exec(p, env, f2, mode, fs),
        ) by {
        lemma_no_pre_bwd(c, body, env, f, mode, fs);
    }
    intro_matches(q, p, mode);
}

/// `while_pre` with fuel `f + 1` gets as far as `While(c, body)` with `f`.
proof fn lemma_no_pre_fwd(
    c: Exp,
    body: Stm,
    env: Env,
    f: nat,
    mode: Mode,
    fs: Seq<Fun>,
)
    ensures
        approx(
            exec(Stm::While(c, Box::new(body)), env, f, mode, fs),
            exec(while_pre(Stm::Nop, c, body), env, f + 1, mode, fs),
        ),
    decreases f,
{
    let p = Stm::While(c, Box::new(body));
    let q = while_pre(Stm::Nop, c, body);
    lemma_while_pre(Stm::Nop, c, body, env, f + 1, mode, fs);
    lemma_approx_refl(exec(p, env, f, mode, fs));
    if let Ev::Val(v) = eval(c, env, mode) {
        if v != 0 {
            if f > 0 {
                // `p` runs `body` with fuel `f - 1`, `q` with fuel `f`
                let f1 = (f - 1) as nat;
                lemma_exec_mono(body, env, f1, f, mode, fs);
                match exec(body, env, f1, mode, fs) {
                    Outcome::Done(env1) => {
                        lemma_no_pre_fwd(c, body, env1, f1, mode, fs);
                        lemma_while_pre(Stm::Nop, c, body, env1, f, mode, fs);
                    },
                    Outcome::Timeout(w) => {
                        // the rest of `q` only adds events
                        if let Outcome::Done(env2) = exec(
                            body,
                            env,
                            f,
                            mode,
                            fs,
                        ) {
                            lemma_while_pre(
                                Stm::Nop,
                                c,
                                body,
                                env2,
                                f,
                                mode,
                                fs,
                            );
                            lemma_events_grow(q, env2, f, mode, fs);
                            lemma_prefix_trans(
                                w.events,
                                env2.world.events,
                                events_of(exec(q, env2, f, mode, fs)),
                            );
                        }
                    },
                    _ => {},
                }
            } else {
                // { p is out of fuel; q goes on from env }
                lemma_events_grow(q, env, 1, mode, fs);
            }
        }
    }
}

/// `While(c, body)` gets as far as `while_pre` with the same fuel.
proof fn lemma_no_pre_bwd(
    c: Exp,
    body: Stm,
    env: Env,
    f: nat,
    mode: Mode,
    fs: Seq<Fun>,
)
    ensures
        approx(
            exec(while_pre(Stm::Nop, c, body), env, f, mode, fs),
            exec(Stm::While(c, Box::new(body)), env, f, mode, fs),
        ),
    decreases f,
{
    let p = Stm::While(c, Box::new(body));
    lemma_while_pre(Stm::Nop, c, body, env, f, mode, fs);
    lemma_approx_refl(exec(p, env, f, mode, fs));
    lemma_events_grow(p, env, f, mode, fs);
    if f > 0 {
        let f1 = (f - 1) as nat;
        if let Ev::Val(v) = eval(c, env, mode) {
            if v != 0 {
                if let Outcome::Done(env1) = exec(body, env, f1, mode, fs) {
                    lemma_while_pre(Stm::Nop, c, body, env1, f1, mode, fs);
                    lemma_no_pre_bwd(c, body, env1, f1, mode, fs);
                }
            }
        }
    }
}

pub fn mk_while_pre(pre: Stm, c: Exp, body: Stm) -> (r: Stm)
    ensures
        r == while_pre(pre, c, body),
{
    Stm::While(
        Exp::Const(1),
        Box::new(
            Stm::Seq(
                Box::new(pre),
                Box::new(Stm::If(c, Box::new(body), Box::new(Stm::Break(0)))),
            ),
        ),
    )
}

// ----- for --------------------------------------------------------------

/// After the body: `if i == h then Break(0) else i := i + 1`.
pub open spec fn for_next(i: Temp, h: Temp) -> Stm {
    Stm::If(
        mk_bin(BinOp::Eq, Exp::Temp(i), Exp::Temp(h)),
        Box::new(Stm::Break(0)),
        Box::new(Stm::Move(i, mk_bin(BinOp::Add, Exp::Temp(i), Exp::Const(1)))),
    )
}

/// One iteration of the `for` loop on counter `i` and bound `h`.
pub open spec fn for_step(i: Temp, h: Temp, body: Stm) -> Stm {
    Stm::Seq(Box::new(body), Box::new(for_next(i, h)))
}

pub open spec fn for_while(i: Temp, h: Temp, body: Stm) -> Stm {
    Stm::While(Exp::Const(1), Box::new(for_step(i, h, body)))
}

/// `for i := lo to hi do body`, with a fresh `h`.  The loop compares before
/// it increments, so `hi = MAX` does not overflow or wrap.  `lemma_for`
/// needs that `body` does not assign `i` or `h`.  For an escaping loop
/// variable, lowering stores `i` in the frame at the start of `body`.
pub open spec fn for_loop(
    i: Temp,
    h: Temp,
    lo: Exp,
    hi: Exp,
    body: Stm,
) -> Stm {
    Stm::Seq(
        Box::new(Stm::Move(i, lo)),
        Box::new(
            Stm::Seq(
                Box::new(Stm::Move(h, hi)),
                Box::new(
                    Stm::If(
                        mk_bin(BinOp::Le, Exp::Temp(i), Exp::Temp(h)),
                        Box::new(for_while(i, h, body)),
                        Box::new(Stm::Nop),
                    ),
                ),
            ),
        ),
    )
}

/// Tiger's `for i := lo to hi do body`, run directly.  `lo` is evaluated
/// into `i`, then `hi` into `h`, each once.  If `lo > hi`, the body never
/// runs; otherwise `tiger_for_from` runs it for `i` = `lo`, ..., `hi`.
pub open spec fn tiger_for(
    i: Temp,
    h: Temp,
    lo: Exp,
    hi: Exp,
    body: Stm,
    env: Env,
    fuel: nat,
    mode: Mode,
    fs: Seq<Fun>,
) -> Outcome {
    match eval(lo, env, mode) {
        Ev::Err(f) => Outcome::Fault(f, env.world),
        Ev::Val(l) => {
            let env1 = set_temp(env, i, l);
            match eval(hi, env1, mode) {
                Ev::Err(f) => Outcome::Fault(f, env1.world),
                Ev::Val(u) => {
                    let env2 = set_temp(env1, h, u);
                    if l <= u {
                        tiger_for_from(i, l, u, body, env2, fuel, mode, fs)
                    } else {
                        Outcome::Done(env2)
                    }
                },
            }
        },
    }
}

/// The iterations for `i` = `v`, ..., `u`, each with one unit of fuel.  The
/// counter's value is `v` itself, not what is read back from `i`.  A
/// `break` in `body` ends the loop.
pub open spec fn tiger_for_from(
    i: Temp,
    v: int,
    u: int,
    body: Stm,
    env: Env,
    fuel: nat,
    mode: Mode,
    fs: Seq<Fun>,
) -> Outcome
    decreases fuel,
{
    if fuel == 0 {
        Outcome::Timeout(env.world)
    } else {
        let g = (fuel - 1) as nat;
        match exec(body, env, g, mode, fs) {
            Outcome::Done(env1) => if v == u {
                Outcome::Done(env1)
            } else {
                tiger_for_from(
                    i,
                    v + 1,
                    u,
                    body,
                    set_temp(env1, i, v + 1),
                    g,
                    mode,
                    fs,
                )
            },
            o => exit_loop(o),
        }
    }
}

proof fn lemma_in_i64(v: int, w: Width)
    requires
        in_range(v, w),
    ensures
        i64::MIN <= v <= i64::MAX,
{
}

/// `for_next` with `i` = `v` <= `u` = `h`: it ends the loop if `v = u`, and
/// otherwise sets `i` to `v + 1`.  Since `v < u <= MAX`, the increment
/// neither wraps around nor overflows.
proof fn lemma_for_next(
    i: Temp,
    h: Temp,
    v: int,
    u: int,
    env: Env,
    fuel: nat,
    mode: Mode,
    fs: Seq<Fun>,
)
    requires
        i != h,
        in_range(v, mode.width),
        in_range(u, mode.width),
        v <= u,
        read_temp(env, i, mode.width) == v,
        read_temp(env, h, mode.width) == u,
    ensures
        exec(for_next(i, h), env, fuel, mode, fs) == if v == u {
            Outcome::Break(0, env)
        } else {
            Outcome::Done(set_temp(env, i, v + 1))
        },
        v < u ==> read_temp(set_temp(env, i, v + 1), i, mode.width) == v + 1,
        v < u ==> read_temp(set_temp(env, i, v + 1), h, mode.width) == u,
{
    let w = mode.width;
    let ti = Exp::Temp(i);
    let one = Exp::Const(1);
    assert(eval(ti, env, mode) == Ev::Val(v));
    assert(eval(Exp::Temp(h), env, mode) == Ev::Val(u));
    // { the test reads v == u }
    assert(
        eval(mk_bin(BinOp::Eq, ti, Exp::Temp(h)), env, mode)
            == Ev::Val(bool_val(v == u))
    );
    if v == u {
        assert(
            exec(Stm::Break(0), env, fuel, mode, fs) == Outcome::Break(0, env)
        );
    } else {
        let inc = mk_bin(BinOp::Add, ti, one);
        lemma_wrap_id(1, w);
        assert(eval(one, env, mode) == Ev::Val(1));
        lemma_wrap_id(v + 1, w);
        // { i + 1 is v + 1 }
        assert(eval(inc, env, mode) == Ev::Val(v + 1));
        assert(
            exec(Stm::Move(i, inc), env, fuel, mode, fs)
                == Outcome::Done(set_temp(env, i, v + 1))
        );
        lemma_in_i64(v + 1, w);
        lemma_set_temp(env, i, v + 1, w);
    }
}

/// The loop of `for_loop`, entered with `i` = `v` <= `u` = `h`.
proof fn lemma_for_while(
    i: Temp,
    h: Temp,
    v: int,
    u: int,
    body: Stm,
    env: Env,
    fuel: nat,
    mode: Mode,
    fs: Seq<Fun>,
)
    requires
        i != h,
        !writes(body, i),
        !writes(body, h),
        in_range(v, mode.width),
        in_range(u, mode.width),
        v <= u,
        read_temp(env, i, mode.width) == v,
        read_temp(env, h, mode.width) == u,
    ensures
        exec(for_while(i, h, body), env, fuel, mode, fs)
            == tiger_for_from(i, v, u, body, env, fuel, mode, fs),
    decreases fuel,
{
    lemma_wrap_id(1, mode.width);
    if fuel > 0 {
        let g = (fuel - 1) as nat;
        // { the loop runs `body; for_next` with fuel `g` }
        assert(exec(for_step(i, h, body), env, g, mode, fs)
            == match exec(body, env, g, mode, fs) {
            Outcome::Done(env1) => exec(for_next(i, h), env1, g, mode, fs),
            o => o,
        });
        if let Outcome::Done(env1) = exec(body, env, g, mode, fs) {
            // { i = v, h = u }: `body` assigns neither
            lemma_no_write(body, i, env, g, mode, fs);
            lemma_no_write(body, h, env, g, mode, fs);
            lemma_for_next(i, h, v, u, env1, g, mode, fs);
            if v != u {
                // { i = v + 1, h = u }
                lemma_for_while(
                    i,
                    h,
                    v + 1,
                    u,
                    body,
                    set_temp(env1, i, v + 1),
                    g,
                    mode,
                    fs,
                );
            }
        }
    }
}

/// `for_loop` runs exactly as Tiger's `for`, provided `body` assigns
/// neither the counter `i` nor the bound `h`.
pub proof fn lemma_for(
    i: Temp,
    h: Temp,
    lo: Exp,
    hi: Exp,
    body: Stm,
    env: Env,
    fuel: nat,
    mode: Mode,
    fs: Seq<Fun>,
)
    requires
        i != h,
        !writes(body, i),
        !writes(body, h),
    ensures
        exec(for_loop(i, h, lo, hi, body), env, fuel, mode, fs)
            == tiger_for(i, h, lo, hi, body, env, fuel, mode, fs),
{
    let w = mode.width;
    let test = mk_bin(BinOp::Le, Exp::Temp(i), Exp::Temp(h));
    let enter = Stm::If(
        test,
        Box::new(for_while(i, h, body)),
        Box::new(Stm::Nop),
    );
    let rest = Stm::Seq(Box::new(Stm::Move(h, hi)), Box::new(enter));
    lemma_eval_in_range(lo, env, mode);
    if let Ev::Val(l) = eval(lo, env, mode) {
        let env1 = set_temp(env, i, l);
        // { i = l }
        assert(
            exec(Stm::Move(i, lo), env, fuel, mode, fs) == Outcome::Done(env1)
        );
        assert(
            exec(for_loop(i, h, lo, hi, body), env, fuel, mode, fs)
                == exec(rest, env1, fuel, mode, fs)
        );
        lemma_eval_in_range(hi, env1, mode);
        if let Ev::Val(u) = eval(hi, env1, mode) {
            let env2 = set_temp(env1, h, u);
            // { i = l, h = u }
            assert(
                exec(Stm::Move(h, hi), env1, fuel, mode, fs)
                    == Outcome::Done(env2)
            );
            assert(
                exec(rest, env1, fuel, mode, fs)
                    == exec(enter, env2, fuel, mode, fs)
            );
            lemma_for_enter(i, h, l, u, env, w);
            assert(eval(Exp::Temp(i), env2, mode) == Ev::Val(l));
            assert(eval(Exp::Temp(h), env2, mode) == Ev::Val(u));
            assert(eval(test, env2, mode) == Ev::Val(bool_val(l <= u)));
            if l <= u {
                lemma_for_while(i, h, l, u, body, env2, fuel, mode, fs);
            } else {
                assert(
                    exec(Stm::Nop, env2, fuel, mode, fs) == Outcome::Done(env2)
                );
            }
        }
    }
}

/// After `i := l; h := u`, `i` reads `l` and `h` reads `u`.
proof fn lemma_for_enter(i: Temp, h: Temp, l: int, u: int, env: Env, w: Width)
    requires
        i != h,
        in_range(l, w),
        in_range(u, w),
    ensures
        read_temp(set_temp(set_temp(env, i, l), h, u), i, w) == l,
        read_temp(set_temp(set_temp(env, i, l), h, u), h, w) == u,
{
    let env1 = set_temp(env, i, l);
    lemma_in_i64(l, w);
    lemma_in_i64(u, w);
    lemma_set_temp(env, i, l, w);
    lemma_set_temp(env1, h, u, w);
    lemma_wrap_id(l, w);
    lemma_wrap_id(u, w);
}

pub fn mk_for(i: Temp, h: Temp, lo: Exp, hi: Exp, body: Stm) -> (r: Stm)
    ensures
        r == for_loop(i, h, lo, hi, body),
{
    let step = Stm::Seq(
        Box::new(body),
        Box::new(
            Stm::If(
                Exp::BinOp(
                    BinOp::Eq,
                    Box::new(Exp::Temp(i)),
                    Box::new(Exp::Temp(h)),
                ),
                Box::new(Stm::Break(0)),
                Box::new(
                    Stm::Move(
                        i,
                        Exp::BinOp(
                            BinOp::Add,
                            Box::new(Exp::Temp(i)),
                            Box::new(Exp::Const(1)),
                        ),
                    ),
                ),
            ),
        ),
    );
    Stm::Seq(
        Box::new(Stm::Move(i, lo)),
        Box::new(
            Stm::Seq(
                Box::new(Stm::Move(h, hi)),
                Box::new(
                    Stm::If(
                        Exp::BinOp(
                            BinOp::Le,
                            Box::new(Exp::Temp(i)),
                            Box::new(Exp::Temp(h)),
                        ),
                        Box::new(Stm::While(Exp::Const(1), Box::new(step))),
                        Box::new(Stm::Nop),
                    ),
                ),
            ),
        ),
    )
}

} // verus!
