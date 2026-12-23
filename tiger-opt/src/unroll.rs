// SPDX-License-Identifier: LicenseRef-MITNC-1.0

//! Loop unrolling.  An innermost loop with at most `max_body` nodes becomes
//! `while c do (b; if c then b)`.  The proof is a simulation in the two
//! directions, because the unrolled loop needs less fuel.

use crate::ir::*;
#[allow(unused_imports)] // used only in specifications and proofs
use crate::refine::*;
use crate::sem::*;
#[allow(unused_imports)] // used only in specifications and proofs
use crate::shape::*;
#[allow(unused_imports)] // used only in specifications and proofs
use crate::wf::*;
use alloc::boxed::Box;
use vstd::prelude::*;

verus! {

/// `q` gets at least as far as `p` with the same fuel.
#[verifier::opaque]
pub open spec fn sim_fwd(p: Stm, q: Stm, mode: Mode) -> bool {
    forall|fs: Seq<Fun>, env: Env, f: nat|
        #![trigger exec(p, env, f, mode, fs)]
        approx(exec(p, env, f, mode, fs), exec(q, env, f, mode, fs))
}

/// `p` gets at least as far as `q` with twice the fuel.
#[verifier::opaque]
pub open spec fn sim_bwd(p: Stm, q: Stm, mode: Mode) -> bool {
    forall|fs: Seq<Fun>, env: Env, f: nat|
        #![trigger exec(q, env, f, mode, fs)]
        approx(exec(q, env, f, mode, fs), exec(p, env, 2 * f, mode, fs))
}

/// `q` gets as far as `p` with the same fuel, and `p` as far as `q` with
/// twice the fuel.  (Opaque: the two directions would trigger each other.)
pub open spec fn sim(p: Stm, q: Stm, mode: Mode) -> bool {
    sim_fwd(p, q, mode) && sim_bwd(p, q, mode)
}

proof fn use_fwd(p: Stm, q: Stm, mode: Mode, env: Env, f: nat, fs: Seq<Fun>)
    requires
        sim_fwd(p, q, mode),
    ensures
        approx(exec(p, env, f, mode, fs), exec(q, env, f, mode, fs)),
{
    reveal(sim_fwd);
}

proof fn use_bwd(p: Stm, q: Stm, mode: Mode, env: Env, f: nat, fs: Seq<Fun>)
    requires
        sim_bwd(p, q, mode),
    ensures
        approx(exec(q, env, f, mode, fs), exec(p, env, 2 * f, mode, fs)),
{
    reveal(sim_bwd);
}

proof fn intro_fwd(p: Stm, q: Stm, mode: Mode)
    requires
        forall|fs: Seq<Fun>, env: Env, f: nat|
            #![trigger exec(p, env, f, mode, fs)]
            approx(exec(p, env, f, mode, fs), exec(q, env, f, mode, fs)),
    ensures
        sim_fwd(p, q, mode),
{
    reveal(sim_fwd);
}

proof fn intro_bwd(p: Stm, q: Stm, mode: Mode)
    requires
        forall|fs: Seq<Fun>, env: Env, f: nat|
            #![trigger exec(q, env, f, mode, fs)]
            approx(exec(q, env, f, mode, fs), exec(p, env, 2 * f, mode, fs)),
    ensures
        sim_bwd(p, q, mode),
{
    reveal(sim_bwd);
}

pub proof fn lemma_sim_equiv(p: Stm, q: Stm, mode: Mode)
    requires
        sim(p, q, mode),
    ensures
        equiv(p, q, mode),
{
    assert forall|fs: Seq<Fun>, env: Env, f: nat|
        #![trigger exec(p, env, f, mode, fs)]
        exists|f2: nat| #[trigger] approx(
            exec(p, env, f, mode, fs),
            exec(q, env, f2, mode, fs),
        ) by {
        use_fwd(p, q, mode, env, f, fs);
    }
    intro_matches(p, q, mode);
    assert forall|fs: Seq<Fun>, env: Env, f: nat|
        #![trigger exec(q, env, f, mode, fs)]
        exists|f2: nat| #[trigger] approx(
            exec(q, env, f, mode, fs),
            exec(p, env, f2, mode, fs),
        ) by {
        use_bwd(p, q, mode, env, f, fs);
    }
    intro_matches(q, p, mode);
}

/// Continue with `s` after an outcome.
pub open spec fn then(
    o: Outcome,
    s: Stm,
    fuel: nat,
    mode: Mode,
    fs: Seq<Fun>,
) -> Outcome {
    match o {
        Outcome::Done(env1) => exec(s, env1, fuel, mode, fs),
        o => o,
    }
}

/// Continue the loop `w` after an outcome of its body: the next iteration
/// after `Done`, the end of the loop after `Break(0, ·)`, and one loop fewer
/// to leave after any other `Break`.
pub open spec fn then_loop(
    o: Outcome,
    w: Stm,
    fuel: nat,
    mode: Mode,
    fs: Seq<Fun>,
) -> Outcome {
    match o {
        Outcome::Done(env1) => exec(w, env1, fuel, mode, fs),
        Outcome::Break(n, env1) => if n == 0 {
            Outcome::Done(env1)
        } else {
            Outcome::Break((n - 1) as nat, env1)
        },
        o => o,
    }
}

/// What comes after an outcome only adds events.
proof fn lemma_then_grows(
    o: Outcome,
    s: Stm,
    fuel: nat,
    mode: Mode,
    fs: Seq<Fun>,
)
    ensures
        prefix(events_of(o), events_of(then(o, s, fuel, mode, fs))),
        prefix(events_of(o), events_of(then_loop(o, s, fuel, mode, fs))),
{
    if let Outcome::Done(env1) = o {
        lemma_events_grow(s, env1, fuel, mode, fs);
    }
}

/// If `o1` ran out of fuel and `o2` gets at least as far, so does what comes
/// after `o2`.
proof fn lemma_then_approx(
    w: World,
    o2: Outcome,
    s: Stm,
    fuel: nat,
    mode: Mode,
    fs: Seq<Fun>,
)
    requires
        approx(Outcome::Timeout(w), o2),
    ensures
        approx(Outcome::Timeout(w), then(o2, s, fuel, mode, fs)),
        approx(Outcome::Timeout(w), then_loop(o2, s, fuel, mode, fs)),
{
    lemma_then_grows(o2, s, fuel, mode, fs);
    lemma_prefix_trans(
        w.events,
        events_of(o2),
        events_of(then(o2, s, fuel, mode, fs)),
    );
    lemma_prefix_trans(
        w.events,
        events_of(o2),
        events_of(then_loop(o2, s, fuel, mode, fs)),
    );
}

proof fn lemma_exec_seq(
    a: Stm,
    b: Stm,
    env: Env,
    f: nat,
    mode: Mode,
    fs: Seq<Fun>,
)
    ensures
        exec(Stm::Seq(Box::new(a), Box::new(b)), env, f, mode, fs) == then(
            exec(a, env, f, mode, fs),
            b,
            f,
            mode,
            fs,
        ),
{
}

proof fn lemma_exec_while_step(
    c: Exp,
    b: Stm,
    env: Env,
    f: nat,
    mode: Mode,
    fs: Seq<Fun>,
)
    requires
        eval(c, env, mode) matches Ev::Val(v) && v != 0,
        f > 0,
    ensures
        exec(Stm::While(c, Box::new(b)), env, f, mode, fs) == then_loop(
            exec(b, env, (f - 1) as nat, mode, fs),
            Stm::While(c, Box::new(b)),
            (f - 1) as nat,
            mode,
            fs,
        ),
{
}

proof fn lemma_exec_if(
    c: Exp,
    a: Stm,
    b: Stm,
    env: Env,
    f: nat,
    mode: Mode,
    fs: Seq<Fun>,
)
    ensures
        exec(Stm::If(c, Box::new(a), Box::new(b)), env, f, mode, fs)
            == match eval(c, env, mode) {
                Ev::Val(v) => if v != 0 {
                    exec(a, env, f, mode, fs)
                } else {
                    exec(b, env, f, mode, fs)
                },
                Ev::Err(e) => Outcome::Fault(e, env.world),
            },
{
}

proof fn lemma_sim_refl(s: Stm, mode: Mode)
    ensures
        sim(s, s, mode),
{
    assert forall|fs: Seq<Fun>, env: Env, f: nat|
        #![trigger exec(s, env, f, mode, fs)]
        approx(exec(s, env, f, mode, fs), exec(s, env, f, mode, fs)) by {
        lemma_approx_refl(exec(s, env, f, mode, fs));
    }
    intro_fwd(s, s, mode);
    assert forall|fs: Seq<Fun>, env: Env, f: nat|
        #![trigger exec(s, env, f, mode, fs)]
        approx(exec(s, env, f, mode, fs), exec(s, env, 2 * f, mode, fs)) by {
        lemma_exec_mono(s, env, f, 2 * f, mode, fs);
    }
    intro_bwd(s, s, mode);
}

proof fn lemma_sim_seq(a: Stm, a2: Stm, b: Stm, b2: Stm, mode: Mode)
    requires
        sim(a, a2, mode),
        sim(b, b2, mode),
    ensures
        sim(
            Stm::Seq(Box::new(a), Box::new(b)),
            Stm::Seq(Box::new(a2), Box::new(b2)),
            mode,
        ),
{
    let p = Stm::Seq(Box::new(a), Box::new(b));
    let q = Stm::Seq(Box::new(a2), Box::new(b2));
    assert forall|fs: Seq<Fun>, env: Env, f: nat|
        #![trigger exec(p, env, f, mode, fs)]
        approx(exec(p, env, f, mode, fs), exec(q, env, f, mode, fs)) by {
        use_fwd(a, a2, mode, env, f, fs);
        match exec(a, env, f, mode, fs) {
            Outcome::Done(env1) => use_fwd(b, b2, mode, env1, f, fs),
            Outcome::Timeout(w) => lemma_then_approx(
                w,
                exec(a2, env, f, mode, fs),
                b2,
                f,
                mode,
                fs,
            ),
            _ => {},
        }
    }
    intro_fwd(p, q, mode);
    assert forall|fs: Seq<Fun>, env: Env, f: nat|
        #![trigger exec(q, env, f, mode, fs)]
        approx(exec(q, env, f, mode, fs), exec(p, env, 2 * f, mode, fs)) by {
        use_bwd(a, a2, mode, env, f, fs);
        match exec(a2, env, f, mode, fs) {
            Outcome::Done(env1) => use_bwd(b, b2, mode, env1, f, fs),
            Outcome::Timeout(w) => lemma_then_approx(
                w,
                exec(a, env, 2 * f, mode, fs),
                b,
                2 * f,
                mode,
                fs,
            ),
            _ => {},
        }
    }
    intro_bwd(p, q, mode);
}

proof fn lemma_sim_if(c: Exp, a: Stm, a2: Stm, b: Stm, b2: Stm, mode: Mode)
    requires
        sim(a, a2, mode),
        sim(b, b2, mode),
    ensures
        sim(
            Stm::If(c, Box::new(a), Box::new(b)),
            Stm::If(c, Box::new(a2), Box::new(b2)),
            mode,
        ),
{
    let p = Stm::If(c, Box::new(a), Box::new(b));
    let q = Stm::If(c, Box::new(a2), Box::new(b2));
    assert forall|fs: Seq<Fun>, env: Env, f: nat|
        #![trigger exec(p, env, f, mode, fs)]
        approx(exec(p, env, f, mode, fs), exec(q, env, f, mode, fs)) by {
        use_fwd(a, a2, mode, env, f, fs);
        use_fwd(b, b2, mode, env, f, fs);
    }
    intro_fwd(p, q, mode);
    assert forall|fs: Seq<Fun>, env: Env, f: nat|
        #![trigger exec(q, env, f, mode, fs)]
        approx(exec(q, env, f, mode, fs), exec(p, env, 2 * f, mode, fs)) by {
        use_bwd(a, a2, mode, env, f, fs);
        use_bwd(b, b2, mode, env, f, fs);
    }
    intro_bwd(p, q, mode);
}

proof fn lemma_sim_while_fwd(
    c: Exp,
    b: Stm,
    b2: Stm,
    mode: Mode,
    env: Env,
    f: nat,
    fs: Seq<Fun>,
)
    requires
        sim_fwd(b, b2, mode),
    ensures
        approx(
            exec(Stm::While(c, Box::new(b)), env, f, mode, fs),
            exec(Stm::While(c, Box::new(b2)), env, f, mode, fs),
        ),
    decreases f,
{
    let q = Stm::While(c, Box::new(b2));
    if let Ev::Val(v) = eval(c, env, mode) {
        if v != 0 && f > 0 {
            let f1 = (f - 1) as nat;
            use_fwd(b, b2, mode, env, f1, fs);
            match exec(b, env, f1, mode, fs) {
                Outcome::Done(env1) =>
                    lemma_sim_while_fwd(c, b, b2, mode, env1, f1, fs),
                // the rest of the loop after `b2` only adds events
                Outcome::Timeout(w) => lemma_then_approx(
                    w,
                    exec(b2, env, f1, mode, fs),
                    q,
                    f1,
                    mode,
                    fs,
                ),
                _ => {},
            }
        }
    }
    lemma_approx_refl(exec(Stm::While(c, Box::new(b)), env, f, mode, fs));
}

proof fn lemma_sim_while_bwd(
    c: Exp,
    b: Stm,
    b2: Stm,
    mode: Mode,
    env: Env,
    f: nat,
    fs: Seq<Fun>,
)
    requires
        sim_bwd(b, b2, mode),
    ensures
        approx(
            exec(Stm::While(c, Box::new(b2)), env, f, mode, fs),
            exec(Stm::While(c, Box::new(b)), env, 2 * f, mode, fs),
        ),
    decreases f,
{
    let p = Stm::While(c, Box::new(b));
    let q = Stm::While(c, Box::new(b2));
    if let Ev::Val(v) = eval(c, env, mode) {
        if v != 0 && f > 0 {
            let f1 = (f - 1) as nat;
            let g = (2 * f - 1) as nat;
            // `b` with fuel `g` gets as far as `b2` with fuel `f1`
            use_bwd(b, b2, mode, env, f1, fs);
            lemma_exec_mono(b, env, 2 * f1, g, mode, fs);
            lemma_approx_trans(
                exec(b2, env, f1, mode, fs),
                exec(b, env, 2 * f1, mode, fs),
                exec(b, env, g, mode, fs),
            );
            match exec(b2, env, f1, mode, fs) {
                Outcome::Done(env1) => {
                    // the next iterations, as far with `g` as with `2 * f1`
                    lemma_sim_while_bwd(c, b, b2, mode, env1, f1, fs);
                    lemma_exec_mono(p, env1, 2 * f1, g, mode, fs);
                    lemma_approx_trans(
                        exec(q, env1, f1, mode, fs),
                        exec(p, env1, 2 * f1, mode, fs),
                        exec(p, env1, g, mode, fs),
                    );
                },
                Outcome::Timeout(w) => lemma_then_approx(
                    w,
                    exec(b, env, g, mode, fs),
                    p,
                    g,
                    mode,
                    fs,
                ),
                _ => {},
            }
        }
    }
    lemma_approx_refl(exec(q, env, f, mode, fs));
}

proof fn lemma_sim_while(c: Exp, b: Stm, b2: Stm, mode: Mode)
    requires
        sim(b, b2, mode),
    ensures
        sim(Stm::While(c, Box::new(b)), Stm::While(c, Box::new(b2)), mode),
{
    let p = Stm::While(c, Box::new(b));
    let q = Stm::While(c, Box::new(b2));
    assert forall|fs: Seq<Fun>, env: Env, f: nat|
        #![trigger exec(p, env, f, mode, fs)]
        approx(exec(p, env, f, mode, fs), exec(q, env, f, mode, fs)) by {
        lemma_sim_while_fwd(c, b, b2, mode, env, f, fs);
    }
    intro_fwd(p, q, mode);
    assert forall|fs: Seq<Fun>, env: Env, f: nat|
        #![trigger exec(q, env, f, mode, fs)]
        approx(exec(q, env, f, mode, fs), exec(p, env, 2 * f, mode, fs)) by {
        lemma_sim_while_bwd(c, b, b2, mode, env, f, fs);
    }
    intro_bwd(p, q, mode);
}

/// The unrolled form of `while c do b`.
pub open spec fn unrolled(c: Exp, b: Stm) -> Stm {
    Stm::While(
        c,
        Box::new(
            Stm::Seq(
                Box::new(b),
                Box::new(Stm::If(c, Box::new(b), Box::new(Stm::Nop))),
            ),
        ),
    )
}

/// The unrolled loop gets as far as the original with the same fuel.
proof fn lemma_unroll_fwd(
    c: Exp,
    b: Stm,
    mode: Mode,
    env: Env,
    f: nat,
    fs: Seq<Fun>,
)
    ensures
        approx(
            exec(Stm::While(c, Box::new(b)), env, f, mode, fs),
            exec(unrolled(c, b), env, f, mode, fs),
        ),
    decreases f,
{
    let w = Stm::While(c, Box::new(b));
    let ifc = Stm::If(c, Box::new(b), Box::new(Stm::Nop));
    let body2 = Stm::Seq(Box::new(b), Box::new(ifc));
    let w2 = Stm::While(c, Box::new(body2));
    assert(w2 == unrolled(c, b));
    lemma_approx_refl(exec(w, env, f, mode, fs));
    if let Ev::Val(v) = eval(c, env, mode) {
        if v != 0 && f > 0 {
            let f1 = (f - 1) as nat;
            lemma_exec_while_step(c, b, env, f, mode, fs);
            lemma_exec_while_step(c, body2, env, f, mode, fs);
            lemma_exec_seq(b, ifc, env, f1, mode, fs);
            // If a copy of `b` breaks, faults, exits or runs out of fuel, both
            // loops end the same way: `Seq` and `If` pass the outcome on to
            // `then_loop`.
            if let Outcome::Done(env1) = exec(b, env, f1, mode, fs) {
                // { w: the next iteration from env1;  w2: `ifc` from env1 }
                assert(
                    exec(w, env, f, mode, fs) == exec(w, env1, f1, mode, fs)
                );
                assert(
                    exec(w2, env, f, mode, fs)
                        == then_loop(
                            exec(ifc, env1, f1, mode, fs),
                            w2,
                            f1,
                            mode,
                            fs,
                        )
                );
                lemma_exec_if(c, b, Stm::Nop, env1, f1, mode, fs);
                if let Ev::Val(v1) = eval(c, env1, mode) {
                    if v1 != 0 {
                        if f1 > 0 {
                            let f2 = (f1 - 1) as nat;
                            lemma_exec_while_step(c, b, env1, f1, mode, fs);
                            // { w runs `b` with f2, w2 runs it with f1 }
                            lemma_exec_mono(b, env1, f2, f1, mode, fs);
                            match exec(b, env1, f2, mode, fs) {
                                Outcome::Done(env2) => {
                                    assert(
                                        exec(w, env, f, mode, fs)
                                            == exec(w, env2, f2, mode, fs)
                                    );
                                    assert(
                                        exec(w2, env, f, mode, fs)
                                            == exec(w2, env2, f1, mode, fs)
                                    );
                                    lemma_exec_mono(w, env2, f2, f1, mode, fs);
                                    lemma_unroll_fwd(c, b, mode, env2, f1, fs);
                                    lemma_approx_trans(
                                        exec(w, env2, f2, mode, fs),
                                        exec(w, env2, f1, mode, fs),
                                        exec(w2, env2, f1, mode, fs),
                                    );
                                },
                                Outcome::Timeout(wd) => {
                                    lemma_then_approx(
                                        wd,
                                        exec(b, env1, f1, mode, fs),
                                        w2,
                                        f1,
                                        mode,
                                        fs,
                                    );
                                },
                                _ => {},
                            }
                        } else {
                            // { w is out of fuel in env1;
                            // w2 goes on from env1 }
                            lemma_events_grow(ifc, env1, f1, mode, fs);
                            lemma_then_approx(
                                env1.world,
                                exec(ifc, env1, f1, mode, fs),
                                w2,
                                f1,
                                mode,
                                fs,
                            );
                        }
                    } else {
                        assert(
                            exec(w2, env1, f1, mode, fs) == Outcome::Done(env1)
                        );
                    }
                }
            }
        }
    }
}

/// The original loop gets as far as the unrolled one with twice the fuel.
proof fn lemma_unroll_bwd(
    c: Exp,
    b: Stm,
    mode: Mode,
    env: Env,
    f: nat,
    fs: Seq<Fun>,
)
    ensures
        approx(
            exec(unrolled(c, b), env, f, mode, fs),
            exec(Stm::While(c, Box::new(b)), env, 2 * f, mode, fs),
        ),
    decreases f,
{
    let w = Stm::While(c, Box::new(b));
    let ifc = Stm::If(c, Box::new(b), Box::new(Stm::Nop));
    let body2 = Stm::Seq(Box::new(b), Box::new(ifc));
    let w2 = Stm::While(c, Box::new(body2));
    assert(w2 == unrolled(c, b));
    lemma_approx_refl(exec(w2, env, f, mode, fs));
    if let Ev::Val(v) = eval(c, env, mode) {
        if v != 0 && f > 0 {
            let f1 = (f - 1) as nat;
            let g = (2 * f - 1) as nat;
            lemma_exec_while_step(c, b, env, 2 * f, mode, fs);
            lemma_exec_while_step(c, body2, env, f, mode, fs);
            lemma_exec_seq(b, ifc, env, f1, mode, fs);
            // { w runs the first `b` with g, w2 with f1 }
            lemma_exec_mono(b, env, f1, g, mode, fs);
            match exec(b, env, f1, mode, fs) {
                Outcome::Done(env1) => {
                    assert(
                        exec(w, env, 2 * f, mode, fs)
                            == exec(w, env1, g, mode, fs)
                    );
                    assert(
                        exec(w2, env, f, mode, fs)
                            == then_loop(
                                exec(ifc, env1, f1, mode, fs),
                                w2,
                                f1,
                                mode,
                                fs,
                            )
                    );
                    lemma_exec_if(c, b, Stm::Nop, env1, f1, mode, fs);
                    if let Ev::Val(v1) = eval(c, env1, mode) {
                        if v1 != 0 {
                            lemma_exec_while_step(c, b, env1, g, mode, fs);
                            assert((g - 1) as nat == 2 * f1);
                            // { w runs the second `b` with 2 * f1, w2 with f1 }
                            lemma_exec_mono(b, env1, f1, 2 * f1, mode, fs);
                            match exec(b, env1, f1, mode, fs) {
                                Outcome::Done(env2) => {
                                    assert(
                                        exec(w, env, 2 * f, mode, fs)
                                            == exec(w, env2, 2 * f1, mode, fs)
                                    );
                                    assert(
                                        exec(w2, env, f, mode, fs)
                                            == exec(w2, env2, f1, mode, fs)
                                    );
                                    lemma_unroll_bwd(c, b, mode, env2, f1, fs);
                                },
                                Outcome::Timeout(wd) => {
                                    lemma_then_approx(
                                        wd,
                                        exec(b, env1, 2 * f1, mode, fs),
                                        w,
                                        2 * f1,
                                        mode,
                                        fs,
                                    );
                                },
                                _ => {},
                            }
                        } else {
                            assert(
                                exec(w2, env1, f1, mode, fs)
                                    == Outcome::Done(env1)
                            );
                        }
                    }
                },
                Outcome::Timeout(wd) => lemma_then_approx(
                    wd,
                    exec(b, env, g, mode, fs),
                    w,
                    g,
                    mode,
                    fs,
                ),
                _ => {},
            }
        }
    }
}

proof fn lemma_unroll(c: Exp, b: Stm, mode: Mode)
    ensures
        sim(Stm::While(c, Box::new(b)), unrolled(c, b), mode),
{
    let p = Stm::While(c, Box::new(b));
    let q = unrolled(c, b);
    assert forall|fs: Seq<Fun>, env: Env, f: nat|
        #![trigger exec(p, env, f, mode, fs)]
        approx(exec(p, env, f, mode, fs), exec(q, env, f, mode, fs)) by {
        lemma_unroll_fwd(c, b, mode, env, f, fs);
    }
    intro_fwd(p, q, mode);
    assert forall|fs: Seq<Fun>, env: Env, f: nat|
        #![trigger exec(q, env, f, mode, fs)]
        approx(exec(q, env, f, mode, fs), exec(p, env, 2 * f, mode, fs)) by {
        lemma_unroll_bwd(c, b, mode, env, f, fs);
    }
    intro_bwd(p, q, mode);
}

/// Code-size bound: at most double, and at most `max_body + 1` extra nodes
/// per loop.
pub open spec fn unroll_size_ok(s: Stm, r: Stm, max_body: nat) -> bool {
    &&& size(r) <= 2 * size(s)
    &&& size(r) <= size(s) + (max_body + 1) * loops(s)
}

proof fn lemma_unrolled_size(c: Exp, b: Stm, max_body: nat)
    requires
        loop_free(b),
        size_e(c) + size(b) <= max_body,
    ensures
        unroll_size_ok(Stm::While(c, Box::new(b)), unrolled(c, b), max_body),
{
    let ifc = Stm::If(c, Box::new(b), Box::new(Stm::Nop));
    let body2 = Stm::Seq(Box::new(b), Box::new(ifc));
    assert(size(Stm::Nop) == 0);
    assert(size(ifc) == 1 + size_e(c) + size(b));
    assert(size(body2) == size(b) + size(ifc));
    assert(unrolled(c, b) == Stm::While(c, Box::new(body2)));
    assert(size(unrolled(c, b)) == 1 + size_e(c) + size(body2));
    assert(size(Stm::While(c, Box::new(b))) == 1 + size_e(c) + size(b));
    assert(loops(Stm::While(c, Box::new(b))) == 1);
    assert((max_body + 1) * 1 == max_body + 1);
}

/// The unrolled loop keeps what the loop guarantees: its `break`s need as
/// many loops, and it makes the same calls.
proof fn lemma_unrolled_keeps_wf(c: Exp, b: Stm)
    ensures
        keeps_wf(Stm::While(c, Box::new(b)), unrolled(c, b)),
{
    let ifc = Stm::If(c, Box::new(b), Box::new(Stm::Nop));
    let body2 = Stm::Seq(Box::new(b), Box::new(ifc));
    assert(unrolled(c, b) == Stm::While(c, Box::new(body2)));
    assert(break_depth(Stm::Nop) == 0);
    assert(break_depth(ifc) == break_depth(b));
    assert(break_depth(body2) == break_depth(b));
    assert forall|fs: Seq<Fun>| calls_ok(Stm::While(c, Box::new(b)), fs)
        implies #[trigger] calls_ok(unrolled(c, b), fs) by {
        assert(calls_ok(b, fs));
        assert(calls_ok(Stm::Nop, fs));
        assert(calls_ok(ifc, fs));
        assert(calls_ok(body2, fs));
    }
}

/// The unrolled loop is well-typed wherever the loop is: it is built from
/// the same condition and body.
proof fn lemma_unrolled_keeps_shapes(c: Exp, b: Stm)
    ensures
        keeps_shapes(Stm::While(c, Box::new(b)), unrolled(c, b)),
{
    let ifc = Stm::If(c, Box::new(b), Box::new(Stm::Nop));
    let body2 = Stm::Seq(Box::new(b), Box::new(ifc));
    assert forall|ct: Cert, n: nat, g: Seq<Ty>|
        stm_ok(Stm::While(c, Box::new(b)), ct, n, g) implies #[trigger] stm_ok(
        unrolled(c, b),
        ct,
        n,
        g,
    ) by {
        assert(stm_ok(Stm::Nop, ct, n, g));
        assert(stm_ok(ifc, ct, n, g));
        assert(stm_ok(body2, ct, n, g));
    }
}

#[allow(clippy::only_used_in_recursion)] // `mode` is for the specs
pub fn unroll_stm(s: Stm, max_body: u64, mode: Ghost<Mode>) -> (r: Stm)
    ensures
        sim(s, r, mode@),
        unroll_size_ok(s, r, max_body as nat),
        keeps_wf(s, r),
        keeps_shapes(s, r),
    decreases s,
{
    let ghost k = max_body as nat + 1;
    match s {
        Stm::Seq(a, b) => {
            let ghost (a0, b0) = (*a, *b);
            let a2 = unroll_stm(*a, max_body, mode);
            let b2 = unroll_stm(*b, max_body, mode);
            proof {
                lemma_sim_seq(a0, a2, b0, b2, mode@);
                lemma_keeps_seq(a0, a2, b0, b2);
                lemma_keeps_shapes_seq(a0, a2, b0, b2);
                assert(
                    k * loops(a0) + k * loops(b0) == k * (loops(a0) + loops(b0))
                )
                    by (nonlinear_arith);
                assert(
                    unroll_size_ok(
                        Stm::Seq(Box::new(a0), Box::new(b0)),
                        Stm::Seq(Box::new(a2), Box::new(b2)),
                        max_body as nat,
                    )
                );
            }
            Stm::Seq(Box::new(a2), Box::new(b2))
        },
        Stm::If(c, a, b) => {
            let ghost (a0, b0) = (*a, *b);
            let a2 = unroll_stm(*a, max_body, mode);
            let b2 = unroll_stm(*b, max_body, mode);
            proof {
                lemma_sim_if(c, a0, a2, b0, b2, mode@);
                lemma_keeps_if(c, c, a0, a2, b0, b2);
                lemma_keeps_shapes_if(c, c, a0, a2, b0, b2);
                assert(
                    k * loops(a0) + k * loops(b0) == k * (loops(a0) + loops(b0))
                )
                    by (nonlinear_arith);
                assert(
                    unroll_size_ok(
                        Stm::If(c, Box::new(a0), Box::new(b0)),
                        Stm::If(c, Box::new(a2), Box::new(b2)),
                        max_body as nat,
                    )
                );
            }
            Stm::If(c, Box::new(a2), Box::new(b2))
        },
        Stm::While(c, b) => {
            let ec = exp_size(&c);
            let sb = stm_size(&b);
            if is_loop_free(&b)
                && ec < SIZE_SAT
                && sb < SIZE_SAT
                && ec + sb <= max_body
            {
                proof {
                    lemma_unroll(c, *b, mode@);
                    lemma_unrolled_size(c, *b, max_body as nat);
                    lemma_unrolled_keeps_wf(c, *b);
                    lemma_unrolled_keeps_shapes(c, *b);
                }
                let c2 = copy_exp(&c);
                let b2 = copy_stm(&b);
                Stm::While(
                    c,
                    Box::new(
                        Stm::Seq(
                            b,
                            Box::new(
                                Stm::If(c2, Box::new(b2), Box::new(Stm::Nop)),
                            ),
                        ),
                    ),
                )
            } else {
                let ghost b0 = *b;
                let b2 = unroll_stm(*b, max_body, mode);
                proof {
                    lemma_sim_while(c, b0, b2, mode@);
                    lemma_keeps_while(c, c, b0, b2);
                    lemma_keeps_shapes_while(c, c, b0, b2);
                    assert(k * (1 + loops(b0)) == k + k * loops(b0))
                        by (nonlinear_arith);
                    assert(k * loops(b0) >= 0) by (nonlinear_arith);
                    assert(
                        unroll_size_ok(
                            Stm::While(c, Box::new(b0)),
                            Stm::While(c, Box::new(b2)),
                            max_body as nat,
                        )
                    );
                }
                Stm::While(c, Box::new(b2))
            }
        },
        other => {
            proof {
                lemma_sim_refl(other, mode@);
                assert(loops(other) == 0);
                assert(unroll_size_ok(other, other, max_body as nat));
            }
            other
        },
    }
}

} // verus!
