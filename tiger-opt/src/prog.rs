//! Whole programs: a table of string literals, a table of functions, and a
//! main statement.
//!
//! `optimize_prog` optimises each function and the main statement, and
//! `theorem_prog_equiv` shows that the result is equivalent.

use crate::ir::*;
use crate::pipeline::*;
#[allow(unused_imports)] // used only in specifications and proofs
use crate::refine::*;
use crate::sem::*;
#[allow(unused_imports)] // used only in specifications and proofs
use crate::shape::*;
use crate::simplify::*;
#[allow(unused_imports)] // used only in specifications and proofs
use crate::wf::*;
use alloc::vec::Vec;
use vstd::prelude::*;

verus! {

// ===== where a program starts ================================================

/// The memory a program starts with: string literal `k` in block `k`.
pub open spec fn init_mem(strs: Seq<Vec<u8>>) -> Mem {
    Mem {
        blocks: Map::new(
            Set::range(0, strs.len()),
            |b: Block| Obj::Bytes(strs[b as int]@),
        ),
        next: strs.len(),
    }
}

/// The state a program starts in, reading `input`.
pub open spec fn init_env(p: Prog, input: Seq<u8>) -> Env {
    Env {
        temps: Map::empty(),
        ptrs: Map::empty(),
        mem: init_mem(p.strs@),
        world: World { events: Seq::empty(), input },
    }
}

/// String literal `k` evaluates to a pointer to its characters.
pub proof fn lemma_init_str(p: Prog, input: Seq<u8>, k: u32, mode: Mode)
    requires
        (k as int) < p.strs@.len(),
    ensures
        peval(PExp::Str(k), init_env(p, input), mode) == PEv::Val(
            Ptr::Ref(k as nat),
        ),
        str_of(init_env(p, input).mem, Ptr::Ref(k as nat))
            == p.strs@[k as int]@,
{
    vstd::set_lib::range_set_properties(0, p.strs@.len());
}

// ===== equivalence of programs ==========================================

/// `b` can stand in for `a`: the same parameters, an equivalent body, and an
/// equivalent result.
pub open spec fn fun_equiv(a: Fun, b: Fun, mode: Mode) -> bool {
    &&& a.params@ == b.params@
    &&& equiv(a.body, b.body, mode)
    &&& arg_equiv(a.result, b.result, mode)
}

/// `fq` replaces each function of `fp` by one that can stand in for it.
pub open spec fn funs_equiv(fp: Seq<Fun>, fq: Seq<Fun>, mode: Mode) -> bool {
    &&& fp.len() == fq.len()
    &&& forall|k: int| 0 <= k < fp.len()
        ==> #[trigger] fun_equiv(fp[k], fq[k], mode)
}

/// Every run of `p` is matched by a run of `q` that gets at least as far,
/// each program with its own functions.  Opaque, like `matches`.
#[verifier::opaque]
pub open spec fn prog_matches(p: Prog, q: Prog, mode: Mode) -> bool {
    forall|env: Env, f: nat|
        #![trigger exec(p.main, env, f, mode, p.funs@)]
        exists|f2: nat| #[trigger] approx(
            exec(p.main, env, f, mode, p.funs@),
            exec(q.main, env, f2, mode, q.funs@),
        )
}

pub open spec fn prog_equiv(p: Prog, q: Prog, mode: Mode) -> bool {
    prog_matches(p, q, mode) && prog_matches(q, p, mode)
}

pub open spec fn prog_match_fuel(
    p: Prog,
    q: Prog,
    mode: Mode,
    env: Env,
    f: nat,
) -> nat {
    choose|f2: nat| #[trigger] approx(
        exec(p.main, env, f, mode, p.funs@),
        exec(q.main, env, f2, mode, q.funs@),
    )
}

pub proof fn use_prog_matches(p: Prog, q: Prog, mode: Mode, env: Env, f: nat)
    requires
        prog_matches(p, q, mode),
    ensures
        approx(
            exec(p.main, env, f, mode, p.funs@),
            exec(
                q.main,
                env,
                prog_match_fuel(p, q, mode, env, f),
                mode,
                q.funs@,
            ),
        ),
{
    reveal(prog_matches);
}

proof fn intro_prog_matches(p: Prog, q: Prog, mode: Mode)
    requires
        forall|env: Env, f: nat|
            #![trigger exec(p.main, env, f, mode, p.funs@)]
            exists|f2: nat| #[trigger] approx(
                exec(p.main, env, f, mode, p.funs@),
                exec(q.main, env, f2, mode, q.funs@),
            ),
    ensures
        prog_matches(p, q, mode),
{
    reveal(prog_matches);
}

/// One direction of `theorem_prog_equiv_sound`.
proof fn lemma_prog_matches_sound(p: Prog, q: Prog, mode: Mode, env: Env)
    requires
        prog_matches(p, q, mode),
    ensures
        forall|r: Env|
            terminates_with(p.main, env, r, mode, p.funs@)
                ==> terminates_with(q.main, env, r, mode, q.funs@),
        forall|n: nat, r: Env|
            breaks_with(p.main, env, n, r, mode, p.funs@)
                ==> breaks_with(q.main, env, n, r, mode, q.funs@),
        forall|e: Fault, w: World|
            faults_with(p.main, env, e, w, mode, p.funs@)
                ==> faults_with(q.main, env, e, w, mode, q.funs@),
        forall|c: int, w: World|
            exits_with(p.main, env, c, w, mode, p.funs@)
                ==> exits_with(q.main, env, c, w, mode, q.funs@),
        diverges(q.main, env, mode, q.funs@)
            ==> diverges(p.main, env, mode, p.funs@),
        forall|t: Seq<Event>| produces(p.main, env, t, mode, p.funs@)
            ==> produces(q.main, env, t, mode, q.funs@),
{
    let (fp, fq) = (p.funs@, q.funs@);
    assert forall|r: Env| terminates_with(p.main, env, r, mode, fp)
        implies terminates_with(q.main, env, r, mode, fq) by {
        let f = choose|f: nat| #[trigger] exec(p.main, env, f, mode, fp)
            == Outcome::Done(r);
        use_prog_matches(p, q, mode, env, f);
    }
    assert forall|n: nat, r: Env| breaks_with(p.main, env, n, r, mode, fp)
        implies breaks_with(q.main, env, n, r, mode, fq) by {
        let f = choose|f: nat| #[trigger] exec(p.main, env, f, mode, fp)
            == Outcome::Break(n, r);
        use_prog_matches(p, q, mode, env, f);
    }
    assert forall|e: Fault, w: World| faults_with(p.main, env, e, w, mode, fp)
        implies faults_with(q.main, env, e, w, mode, fq) by {
        let f = choose|f: nat| #[trigger] exec(p.main, env, f, mode, fp)
            == Outcome::Fault(e, w);
        use_prog_matches(p, q, mode, env, f);
    }
    assert forall|c: int, w: World| exits_with(p.main, env, c, w, mode, fp)
        implies exits_with(q.main, env, c, w, mode, fq) by {
        let f = choose|f: nat| #[trigger] exec(p.main, env, f, mode, fp)
            == Outcome::Exit(c, w);
        use_prog_matches(p, q, mode, env, f);
    }
    if diverges(q.main, env, mode, fq) && !diverges(p.main, env, mode, fp) {
        let f = choose|f: nat| !(
            #[trigger] exec(p.main, env, f, mode, fp) is Timeout
        );
        use_prog_matches(p, q, mode, env, f);
        assert(
            exec(q.main, env, prog_match_fuel(p, q, mode, env, f), mode, fq)
                is Timeout
        );
    }
    assert forall|t: Seq<Event>| produces(p.main, env, t, mode, fp)
        implies produces(q.main, env, t, mode, fq) by {
        let f = choose|f: nat| prefix(
            t,
            #[trigger] events_of(exec(p.main, env, f, mode, fp)),
        );
        use_prog_matches(p, q, mode, env, f);
        let f2 = prog_match_fuel(p, q, mode, env, f);
        let (op, oq) = (
            exec(p.main, env, f, mode, fp),
            exec(q.main, env, f2, mode, fq),
        );
        if let Outcome::Timeout(w) = op {
            lemma_prefix_trans(t, w.events, events_of(oq));
        }
        assert(prefix(t, events_of(oq)));
    }
}

/// Equivalent programs have the same observable behaviour from every state:
/// they terminate with the same states, fault and exit the same way after
/// the same events, diverge together, and get through the same finite
/// sequences of events.  (A `break` cannot leave a well-formed program;
/// equivalent programs would agree on it too.)
pub proof fn theorem_prog_equiv_sound(p: Prog, q: Prog, mode: Mode, env: Env)
    requires
        prog_equiv(p, q, mode),
    ensures
        forall|r: Env|
            terminates_with(p.main, env, r, mode, p.funs@)
                <==> terminates_with(q.main, env, r, mode, q.funs@),
        forall|n: nat, r: Env|
            breaks_with(p.main, env, n, r, mode, p.funs@)
                <==> breaks_with(q.main, env, n, r, mode, q.funs@),
        forall|e: Fault, w: World|
            faults_with(p.main, env, e, w, mode, p.funs@)
                <==> faults_with(q.main, env, e, w, mode, q.funs@),
        forall|c: int, w: World|
            exits_with(p.main, env, c, w, mode, p.funs@)
                <==> exits_with(q.main, env, c, w, mode, q.funs@),
        diverges(p.main, env, mode, p.funs@)
            <==> diverges(q.main, env, mode, q.funs@),
        forall|t: Seq<Event>|
            produces(p.main, env, t, mode, p.funs@)
                <==> produces(q.main, env, t, mode, q.funs@),
{
    lemma_prog_matches_sound(p, q, mode, env);
    lemma_prog_matches_sound(q, p, mode, env);
}

// ===== replacing the functions ==========================================

proof fn lemma_funs_equiv_sym(fp: Seq<Fun>, fq: Seq<Fun>, mode: Mode)
    requires
        funs_equiv(fp, fq, mode),
    ensures
        funs_equiv(fq, fp, mode),
{
    assert forall|k: int| 0 <= k < fq.len() implies #[trigger] fun_equiv(
        fq[k],
        fp[k],
        mode,
    ) by {
        assert(fun_equiv(fp[k], fq[k], mode));
        let (rp, rq) = (fp[k].result, fq[k].result);
        assert forall|env: Env| #[trigger] eval_arg(rp, env, mode) == eval_arg(
            rq,
            env,
            mode,
        ) by {
            assert(eval_arg(rq, env, mode) == eval_arg(rp, env, mode));
        }
    }
}

/// A run of `s` under `fp`, run under `fq` instead, gets at least as far
/// with the fuel returned.
proof fn lemma_replace(
    s: Stm,
    env: Env,
    f: nat,
    mode: Mode,
    fp: Seq<Fun>,
    fq: Seq<Fun>,
) -> (g: nat)
    requires
        funs_equiv(fp, fq, mode),
    ensures
        approx(exec(s, env, f, mode, fp), exec(s, env, g, mode, fq)),
    decreases f, s, 1nat,
{
    lemma_approx_refl(exec(s, env, f, mode, fp));
    match s {
        Stm::Seq(a, b) => {
            let ga = lemma_replace(*a, env, f, mode, fp, fq);
            match exec(*a, env, f, mode, fp) {
                Outcome::Done(env1) => {
                    let gb = lemma_replace(*b, env1, f, mode, fp, fq);
                    // both parts with the larger fuel
                    let g = max(ga, gb);
                    lemma_exec_mono(*a, env, ga, g, mode, fq);
                    lemma_exec_mono(*b, env1, gb, g, mode, fq);
                    lemma_approx_trans(
                        exec(*b, env1, f, mode, fp),
                        exec(*b, env1, gb, mode, fq),
                        exec(*b, env1, g, mode, fq),
                    );
                    g
                },
                Outcome::Timeout(w) => {
                    // under `fq`, `a` gets at least as far, and `b` only adds
                    // events
                    if let Outcome::Done(env2) = exec(*a, env, ga, mode, fq) {
                        lemma_events_grow(*b, env2, ga, mode, fq);
                        lemma_prefix_trans(
                            w.events,
                            env2.world.events,
                            events_of(exec(*b, env2, ga, mode, fq)),
                        );
                    }
                    ga
                },
                _ => ga,
            }
        },
        Stm::If(c, a, b) => match eval(c, env, mode) {
            Ev::Val(v) => if v != 0 {
                lemma_replace(*a, env, f, mode, fp, fq)
            } else {
                lemma_replace(*b, env, f, mode, fp, fq)
            },
            Ev::Err(_) => f,
        },
        Stm::While(c, b) => {
            if let Ev::Val(v) = eval(c, env, mode) {
                if v != 0 && f > 0 {
                    let f1 = (f - 1) as nat;
                    let g1 = lemma_replace(*b, env, f1, mode, fp, fq);
                    match exec(*b, env, f1, mode, fp) {
                        Outcome::Done(env1) => {
                            let g2 = lemma_replace(s, env1, f1, mode, fp, fq);
                            // the body and the rest of the loop with the larger
                            // fuel
                            let g = max(g1, g2);
                            lemma_exec_mono(*b, env, g1, g, mode, fq);
                            lemma_exec_mono(s, env1, g2, g, mode, fq);
                            lemma_approx_trans(
                                exec(s, env1, f1, mode, fp),
                                exec(s, env1, g2, mode, fq),
                                exec(s, env1, g, mode, fq),
                            );
                            g + 1
                        },
                        Outcome::Timeout(w) => {
                            // the rest of the loop only adds events
                            if let Outcome::Done(env2) = exec(
                                *b,
                                env,
                                g1,
                                mode,
                                fq,
                            ) {
                                lemma_events_grow(s, env2, g1, mode, fq);
                                lemma_prefix_trans(
                                    w.events,
                                    env2.world.events,
                                    events_of(exec(s, env2, g1, mode, fq)),
                                );
                            }
                            g1 + 1
                        },
                        _ => g1 + 1,
                    }
                } else {
                    f
                }
            } else {
                f
            }
        },
        Stm::Call(_, _, _) => lemma_replace_call(s, env, f, mode, fp, fq),
        _ => f,
    }
}

/// `lemma_replace` for a call: the old body under the new table gets at
/// least as far (`lemma_replace`, with a unit of fuel less), and so does
/// the new body in its place (`matches`), with the same result.
proof fn lemma_replace_call(
    s: Stm,
    env: Env,
    f: nat,
    mode: Mode,
    fp: Seq<Fun>,
    fq: Seq<Fun>,
) -> (g: nat)
    requires
        s is Call,
        funs_equiv(fp, fq, mode),
    ensures
        approx(exec(s, env, f, mode, fp), exec(s, env, g, mode, fq)),
    decreases f, s, 0nat,
{
    lemma_approx_refl(exec(s, env, f, mode, fp));
    match s {
        Stm::Call(d, k, a) => {
            if let Evs::Vals(vs) = eval_args(a, env, mode) {
                if k < fp.len() && f > 0 {
                    let (fun_p, fun_q) = (fp[k as int], fq[k as int]);
                    assert(fun_equiv(fun_p, fun_q, mode));
                    let env0 = entry(fun_p, vs, env);
                    assert(entry(fun_q, vs, env) == env0);
                    let f1 = (f - 1) as nat;
                    // the old body under the new table ...
                    let g1 = lemma_replace(fun_p.body, env0, f1, mode, fp, fq);
                    // ... and the new body in its place
                    use_matches(fun_p.body, fun_q.body, mode, env0, g1, fq);
                    let g2 = match_fuel(
                        fun_p.body,
                        fun_q.body,
                        mode,
                        env0,
                        g1,
                        fq,
                    );
                    lemma_approx_trans(
                        exec(fun_p.body, env0, f1, mode, fp),
                        exec(fun_p.body, env0, g1, mode, fq),
                        exec(fun_q.body, env0, g2, mode, fq),
                    );
                    match exec(fun_p.body, env0, f1, mode, fp) {
                        Outcome::Timeout(_) => {
                            // returning keeps the callee's events
                            if let Some(env2) = end_env(
                                exec(fun_q.body, env0, g2, mode, fq),
                            ) {
                                let r = eval_arg(fun_q.result, env2, mode);
                                if let VEv::Val(v) = r {
                                    let back = after(env, env2.mem, env2.world);
                                    lemma_give(back, d, Some(v));
                                }
                            }
                        },
                        o => {
                            // { the same results }
                            if let Some(env1) = end_env(o) {
                                assert(eval_arg(fun_q.result, env1, mode)
                                    == eval_arg(fun_p.result, env1, mode));
                            }
                        },
                    }
                    g2 + 1
                } else {
                    f
                }
            } else {
                f
            }
        },
        _ => f,
    }
}

/// **Replacing the functions and the main statement by equivalent ones
/// gives an equivalent program.**
pub proof fn theorem_prog_equiv(p: Prog, q: Prog, mode: Mode)
    requires
        funs_equiv(p.funs@, q.funs@, mode),
        equiv(p.main, q.main, mode),
    ensures
        prog_equiv(p, q, mode),
{
    let (fp, fq) = (p.funs@, q.funs@);
    lemma_funs_equiv_sym(fp, fq, mode);
    assert forall|env: Env, f: nat|
        #![trigger exec(p.main, env, f, mode, fp)]
        exists|f2: nat| #[trigger] approx(
            exec(p.main, env, f, mode, fp),
            exec(q.main, env, f2, mode, fq),
        ) by {
        // the new main statement under the old functions ...
        use_matches(p.main, q.main, mode, env, f, fp);
        let f1 = match_fuel(p.main, q.main, mode, env, f, fp);
        // ... and under the new ones
        let f2 = lemma_replace(q.main, env, f1, mode, fp, fq);
        lemma_approx_trans(
            exec(p.main, env, f, mode, fp),
            exec(q.main, env, f1, mode, fp),
            exec(q.main, env, f2, mode, fq),
        );
    }
    intro_prog_matches(p, q, mode);
    assert forall|env: Env, f: nat|
        #![trigger exec(q.main, env, f, mode, fq)]
        exists|f2: nat| #[trigger] approx(
            exec(q.main, env, f, mode, fq),
            exec(p.main, env, f2, mode, fp),
        ) by {
        // the new main statement under the old functions ...
        let f1 = lemma_replace(q.main, env, f, mode, fq, fp);
        // ... and the old main statement in its place
        use_matches(q.main, p.main, mode, env, f1, fp);
        let f2 = match_fuel(q.main, p.main, mode, env, f1, fp);
        lemma_approx_trans(
            exec(q.main, env, f, mode, fq),
            exec(q.main, env, f1, mode, fp),
            exec(p.main, env, f2, mode, fp),
        );
    }
    intro_prog_matches(q, p, mode);
}

// ===== optimising a program =============================================

/// A program whose main statement and functions keep what the old ones
/// guarantee, with the same parameters and sorts of results, is
/// well-formed if the old one is.
proof fn lemma_optimized_wf(p: Prog, q: Prog)
    requires
        p.funs@.len() == q.funs@.len(),
        forall|k: int| 0 <= k < p.funs@.len()
            ==> #[trigger] p.funs@[k].params@ == q.funs@[k].params@,
        forall|k: int|
            0 <= k < p.funs@.len() ==> #[trigger] arg_sort(p.funs@[k].result)
                == arg_sort(q.funs@[k].result),
        keeps_wf(p.main, q.main),
        forall|k: int| 0 <= k < p.funs@.len()
            ==> #[trigger] keeps_wf(p.funs@[k].body, q.funs@[k].body),
    ensures
        wf_prog(p) ==> wf_prog(q),
{
    let (fp, fq) = (p.funs@, q.funs@);
    if wf_prog(p) {
        // calls are checked against the parameters and the sorts of the
        // results, which have not changed
        lemma_calls_ok_tables(q.main, fp, fq);
        assert(calls_ok(q.main, fp));
        assert forall|k: int| 0 <= k < fq.len() implies #[trigger] body_ok(
            fq[k].body,
            fq,
        ) by {
            assert(body_ok(fp[k].body, fp));
            assert(keeps_wf(fp[k].body, fq[k].body));
            assert(calls_ok(fq[k].body, fp));
            lemma_calls_ok_tables(fq[k].body, fp, fq);
        }
    }
}

fn copy_params(v: &[Dst]) -> (r: Vec<Dst>)
    ensures
        r@ == v@,
{
    let mut r: Vec<Dst> = Vec::new();
    let mut i: usize = 0;
    while i < v.len()
        invariant
            i <= v.len(),
            r@ == v@.subrange(0, i as int),
        decreases v.len() - i,
    {
        r.push(v[i]);
        i += 1;
        proof {
            assert(r@ =~= v@.subrange(0, i as int));
        }
    }
    proof {
        assert(v@.subrange(0, v@.len() as int) =~= v@);
    }
    r
}

/// Run `passes` on the main statement and on every function body, and
/// simplify every function's result.  The string literals stay as they
/// are, so the optimised program starts in the same state.
pub fn optimize_prog(passes: &[Pass], p: Prog, mode: Mode) -> (q: Prog)
    ensures
        prog_equiv(p, q, mode),
        wf_prog(p) ==> wf_prog(q),
        forall|c: Cert| shapes_ok(p, c) ==> #[trigger] shapes_ok(q, c),
        q.strs == p.strs,
        forall|input: Seq<u8>| init_env(q, input) == init_env(p, input),
        q.funs@.len() == p.funs@.len(),
        size(q.main) <= growth_bound(passes@) * size(p.main),
        forall|k: int|
            0 <= k < p.funs@.len()
                ==> size(#[trigger] q.funs@[k].body) <= growth_bound(passes@)
                * size(p.funs@[k].body),
{
    let ghost p0 = p;
    let Prog { strs: lits, funs: old, main: old_main } = p;
    let ghost bound = growth_bound(passes@);
    let mut funs: Vec<Fun> = Vec::new();
    let mut i: usize = 0;
    while i < old.len()
        invariant
            old@ == p0.funs@,
            i <= old@.len(),
            funs@.len() == i,
            bound == growth_bound(passes@),
            forall|k: int| 0 <= k < i
                ==> #[trigger] fun_equiv(old@[k], funs@[k], mode),
            forall|k: int| 0 <= k < i
                ==> #[trigger] keeps_wf(old@[k].body, funs@[k].body),
            forall|k: int|
                0 <= k < i ==> #[trigger] keeps_shapes(
                    old@[k].body,
                    funs@[k].body,
                ),
            forall|k: int|
                0 <= k < i ==> #[trigger] keeps_arg(
                    old@[k].result,
                    funs@[k].result,
                ),
            forall|k: int|
                0 <= k < i ==> #[trigger] arg_sort(old@[k].result) == arg_sort(
                    funs@[k].result,
                ),
            forall|k: int| 0 <= k < i
                ==> size(#[trigger] funs@[k].body)
                    <= bound * size(old@[k].body),
        decreases old@.len() - i,
    {
        let fun = &old[i];
        let body = optimize(passes, copy_stm(&fun.body), mode);
        let result = simplify_arg(copy_arg(&fun.result), mode);
        let params = copy_params(&fun.params);
        let ghost prev = funs@;
        let new = Fun { params, body, result };
        proof {
            assert(fun_equiv(old@[i as int], new, mode));
        }
        funs.push(new);
        proof {
            assert(funs@ == prev.push(new));
            assert forall|k: int| 0 <= k < i + 1 implies #[trigger] fun_equiv(
                old@[k],
                funs@[k],
                mode,
            ) by {
                if k < i {
                    assert(funs@[k] == prev[k]);
                }
            }
            assert forall|k: int| 0 <= k < i + 1 implies #[trigger] keeps_wf(
                old@[k].body,
                funs@[k].body,
            ) by {
                if k < i {
                    assert(funs@[k] == prev[k]);
                }
            }
            assert forall|k: int|
                0 <= k < i + 1 implies #[trigger] keeps_shapes(
                old@[k].body,
                funs@[k].body,
            ) by {
                if k < i {
                    assert(funs@[k] == prev[k]);
                }
            }
            assert forall|k: int| 0 <= k < i + 1 implies #[trigger] keeps_arg(
                old@[k].result,
                funs@[k].result,
            ) by {
                if k < i {
                    assert(funs@[k] == prev[k]);
                }
            }
            assert forall|k: int| 0 <= k < i + 1 implies #[trigger] arg_sort(
                old@[k].result,
            ) == arg_sort(funs@[k].result) by {
                if k < i {
                    assert(funs@[k] == prev[k]);
                }
            }
            assert forall|k: int| 0 <= k < i + 1 implies size(
                #[trigger] funs@[k].body,
            )
                <= bound * size(old@[k].body) by {
                if k < i {
                    assert(funs@[k] == prev[k]);
                }
            }
        }
        i += 1;
    }
    let main = optimize(passes, old_main, mode);
    let q = Prog { strs: lits, funs, main };
    proof {
        theorem_prog_equiv(p0, q, mode);
        assert forall|k: int| 0 <= k < p0.funs@.len()
            implies #[trigger] p0.funs@[k].params@
            == q.funs@[k].params@ by {
            assert(fun_equiv(old@[k], funs@[k], mode));
        }
        let n = p0.funs@.len();
        assert forall|k: int| 0 <= k < n implies #[trigger] arg_sort(
            p0.funs@[k].result,
        ) == arg_sort(q.funs@[k].result) by {
            assert(arg_sort(old@[k].result) == arg_sort(funs@[k].result));
        }
        lemma_optimized_wf(p0, q);
        // { the same parameters and literals; bodies and results keep the
        //   types }
        assert forall|k: int| 0 <= k < n implies #[trigger] keeps_shapes(
            p0.funs@[k].body,
            q.funs@[k].body,
        ) by {
            assert(keeps_shapes(old@[k].body, funs@[k].body));
        }
        assert forall|k: int| 0 <= k < n implies #[trigger] keeps_arg(
            p0.funs@[k].result,
            q.funs@[k].result,
        ) by {
            assert(keeps_arg(old@[k].result, funs@[k].result));
        }
        lemma_keeps_shapes_prog(p0, q);
    }
    q
}

} // verus!
