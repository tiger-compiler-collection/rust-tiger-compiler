//! What the type checker guarantees of a program, stated on the IR
//! (`wf_prog`), and the checker `check_prog`.
//!
//! In a well-formed program, each call fits the function that it calls, and
//! no `break` leaves a function body.  Each pass keeps these properties
//! (`keeps_wf`).

use crate::ir::*;
#[allow(unused_imports)] // used only in specifications and proofs
use crate::sem::*;
#[allow(unused_imports)] // used only in specifications and proofs
use alloc::boxed::Box;
use vstd::prelude::*;

verus! {

// ===== well-formed programs =============================================

/// Main and every function body: no `break` leaves it, and every call in it
/// names a function of `fs` with one argument per parameter.
pub open spec fn body_ok(s: Stm, fs: Seq<Fun>) -> bool {
    break_depth(s) == 0 && calls_ok(s, fs)
}

pub open spec fn wf_prog(p: Prog) -> bool {
    &&& body_ok(p.main, p.funs@)
    &&& forall|k: int| 0 <= k < p.funs@.len()
        ==> #[trigger] body_ok(p.funs@[k].body, p.funs@)
}

/// Check a program, typically the output of lowering.
pub fn check_prog(p: &Prog) -> (r: bool)
    ensures
        r == wf_prog(*p),
{
    if break_depth_of(&p.main) != 0 || !check_calls(&p.main, &p.funs) {
        return false;
    }
    let mut i: usize = 0;
    while i < p.funs.len()
        invariant
            i <= p.funs@.len(),
            body_ok(p.main, p.funs@),
            forall|k: int| 0 <= k < i
                ==> #[trigger] body_ok(p.funs@[k].body, p.funs@),
        decreases p.funs@.len() - i,
    {
        let body = &p.funs[i].body;
        if break_depth_of(body) != 0 || !check_calls(body, &p.funs) {
            proof {
                // function `i` is the witness
                assert(!body_ok(p.funs@[i as int].body, p.funs@));
            }
            return false;
        }
        i += 1;
    }
    true
}

// ===== what well-formedness means for a run =============================

/// The arguments give one value each, of the sort of its expression.
pub proof fn lemma_eval_args_sorts(a: Args, env: Env, mode: Mode)
    ensures
        eval_args(a, env, mode) matches Evs::Vals(vs) ==> {
            &&& vs.len() == arg_sorts(a).len()
            &&& forall|k: int|
                0 <= k < vs.len() ==> #[trigger] val_sort(vs[k])
                    == arg_sorts(a)[k]
        },
    decreases a,
{
    reveal(eval_args);
    if let Args::Cons(x, r) = a {
        lemma_eval_args_sorts(*r, env, mode);
        if let Evs::Vals(vs) = eval_args(a, env, mode) {
            let rest = eval_args(*r, env, mode)->Vals_0;
            let v = eval_arg(x, env, mode)->Val_0;
            assert(vs == seq![v] + rest);
            assert forall|k: int| 0 <= k < vs.len() implies #[trigger] val_sort(
                vs[k],
            ) == arg_sorts(a)[k] by {
                if k > 0 {
                    assert(vs[k] == rest[k - 1]);
                }
            }
        }
    }
}

/// A statement whose `break`s need at most `d` enclosing loops leaves by a
/// `break` only with fewer than `d` loops still to leave.
pub proof fn lemma_break_depth(
    s: Stm,
    d: nat,
    env: Env,
    fuel: nat,
    mode: Mode,
    fs: Seq<Fun>,
)
    requires
        break_depth(s) <= d,
    ensures
        exec(s, env, fuel, mode, fs) matches Outcome::Break(n, _) ==> n < d,
    decreases fuel, s,
{
    match s {
        Stm::Seq(a, b) => {
            lemma_break_depth(*a, d, env, fuel, mode, fs);
            if let Outcome::Done(env1) = exec(*a, env, fuel, mode, fs) {
                lemma_break_depth(*b, d, env1, fuel, mode, fs);
            }
        },
        Stm::If(_, a, b) => {
            lemma_break_depth(*a, d, env, fuel, mode, fs);
            lemma_break_depth(*b, d, env, fuel, mode, fs);
        },
        Stm::While(_, b) => {
            if fuel > 0 {
                let f1 = (fuel - 1) as nat;
                // the body may need one loop more: this one
                lemma_break_depth(*b, d + 1, env, f1, mode, fs);
                if let Outcome::Done(env1) = exec(*b, env, f1, mode, fs) {
                    lemma_break_depth(s, d, env1, f1, mode, fs);
                }
            }
        },
        _ => {},
    }
}

/// **In a well-formed program, neither the main statement nor a function
/// body ends in a `break`.**
pub proof fn theorem_wf_no_break(p: Prog, env: Env, fuel: nat, mode: Mode)
    requires
        wf_prog(p),
    ensures
        !(exec(p.main, env, fuel, mode, p.funs@) is Break),
        forall|k: int|
            0 <= k < p.funs@.len()
                ==> !(
                    #[trigger] exec(p.funs@[k].body, env, fuel, mode, p.funs@)
                        is Break
                ),
{
    lemma_break_depth(p.main, 0, env, fuel, mode, p.funs@);
    assert forall|k: int| 0 <= k < p.funs@.len() implies !(#[trigger] exec(
        p.funs@[k].body,
        env,
        fuel,
        mode,
        p.funs@,
    ) is Break) by {
        assert(body_ok(p.funs@[k].body, p.funs@));
        lemma_break_depth(p.funs@[k].body, 0, env, fuel, mode, p.funs@);
    }
}

// ===== passes keep well-formedness ======================================

/// `r` keeps what `s` guarantees: its `break`s need no more loops, and it
/// makes no call that `s` could not make.
pub open spec fn keeps_wf(s: Stm, r: Stm) -> bool {
    &&& break_depth(r) <= break_depth(s)
    &&& forall|fs: Seq<Fun>| calls_ok(s, fs) ==> #[trigger] calls_ok(r, fs)
}

pub proof fn lemma_keeps_refl(s: Stm)
    ensures
        keeps_wf(s, s),
{
}

pub proof fn lemma_keeps_trans(s: Stm, q: Stm, r: Stm)
    requires
        keeps_wf(s, q),
        keeps_wf(q, r),
    ensures
        keeps_wf(s, r),
{
    assert forall|fs: Seq<Fun>| calls_ok(s, fs) implies #[trigger] calls_ok(
        r,
        fs,
    ) by {
        assert(calls_ok(q, fs));
    }
}

/// `Nop` can replace anything.
pub proof fn lemma_keeps_nop(s: Stm)
    ensures
        keeps_wf(s, Stm::Nop),
{
}

pub proof fn lemma_keeps_seq(a: Stm, a2: Stm, b: Stm, b2: Stm)
    requires
        keeps_wf(a, a2),
        keeps_wf(b, b2),
    ensures
        keeps_wf(
            Stm::Seq(Box::new(a), Box::new(b)),
            Stm::Seq(Box::new(a2), Box::new(b2)),
        ),
{
    let s = Stm::Seq(Box::new(a), Box::new(b));
    assert forall|fs: Seq<Fun>| calls_ok(s, fs) implies #[trigger] calls_ok(
        Stm::Seq(Box::new(a2), Box::new(b2)),
        fs,
    ) by {
        assert(calls_ok(a2, fs) && calls_ok(b2, fs));
    }
}

/// Either part of a sequence can replace it.
pub proof fn lemma_keeps_seq_part(a: Stm, b: Stm)
    ensures
        keeps_wf(Stm::Seq(Box::new(a), Box::new(b)), a),
        keeps_wf(Stm::Seq(Box::new(a), Box::new(b)), b),
{
}

pub proof fn lemma_keeps_if(c: Exp, c2: Exp, a: Stm, a2: Stm, b: Stm, b2: Stm)
    requires
        keeps_wf(a, a2),
        keeps_wf(b, b2),
    ensures
        keeps_wf(
            Stm::If(c, Box::new(a), Box::new(b)),
            Stm::If(c2, Box::new(a2), Box::new(b2)),
        ),
{
    let s = Stm::If(c, Box::new(a), Box::new(b));
    assert forall|fs: Seq<Fun>| calls_ok(s, fs) implies #[trigger] calls_ok(
        Stm::If(c2, Box::new(a2), Box::new(b2)),
        fs,
    ) by {
        assert(calls_ok(a2, fs) && calls_ok(b2, fs));
    }
}

/// Either branch can replace an `If`.
pub proof fn lemma_keeps_if_branch(c: Exp, a: Stm, b: Stm)
    ensures
        keeps_wf(Stm::If(c, Box::new(a), Box::new(b)), a),
        keeps_wf(Stm::If(c, Box::new(a), Box::new(b)), b),
{
}

pub proof fn lemma_keeps_while(c: Exp, c2: Exp, b: Stm, b2: Stm)
    requires
        keeps_wf(b, b2),
    ensures
        keeps_wf(Stm::While(c, Box::new(b)), Stm::While(c2, Box::new(b2))),
{
    let s = Stm::While(c, Box::new(b));
    assert forall|fs: Seq<Fun>| calls_ok(s, fs) implies #[trigger] calls_ok(
        Stm::While(c2, Box::new(b2)),
        fs,
    ) by {
        assert(calls_ok(b2, fs));
    }
}

pub proof fn lemma_keeps_call(d: Option<Dst>, k: FunId, a: Args, a2: Args)
    requires
        arg_sorts(a2) == arg_sorts(a),
    ensures
        keeps_wf(Stm::Call(d, k, a), Stm::Call(d, k, a2)),
{
}

pub proof fn lemma_keeps_rtcall(d: Option<Dst>, f: Rt, a: Args, a2: Args)
    requires
        arg_sorts(a2) == arg_sorts(a),
    ensures
        keeps_wf(Stm::RtCall(d, f, a), Stm::RtCall(d, f, a2)),
{
}

/// Whether calls are fine depends only on how many functions there are,
/// on their parameters, and on the sorts of their results.
pub proof fn lemma_calls_ok_tables(s: Stm, fp: Seq<Fun>, fq: Seq<Fun>)
    requires
        fp.len() == fq.len(),
        forall|k: int|
            0 <= k < fp.len() ==> #[trigger] fp[k].params@ == fq[k].params@,
        forall|k: int|
            0 <= k < fp.len() ==> #[trigger] arg_sort(fp[k].result) == arg_sort(
                fq[k].result,
            ),
    ensures
        calls_ok(s, fp) == calls_ok(s, fq),
    decreases s,
{
    match s {
        Stm::Call(_, k, _) => {
            if (k as int) < fp.len() {
                assert(fp[k as int].params@ == fq[k as int].params@);
                assert(arg_sort(fp[k as int].result) == arg_sort(
                    fq[k as int].result,
                ));
            }
        },
        Stm::Seq(a, b) => {
            lemma_calls_ok_tables(*a, fp, fq);
            lemma_calls_ok_tables(*b, fp, fq);
        },
        Stm::If(_, a, b) => {
            lemma_calls_ok_tables(*a, fp, fq);
            lemma_calls_ok_tables(*b, fp, fq);
        },
        Stm::While(_, b) => lemma_calls_ok_tables(*b, fp, fq),
        _ => {},
    }
}

} // verus!
