// SPDX-License-Identifier: LicenseRef-MITNC-1.0

//! Passes in sequence.  `run_pipeline` gives the program after each pass.  It
//! proves that each step and each prefix is correct, and it bounds the size.

use crate::fold::*;
use crate::ir::*;
#[allow(unused_imports)] // used only in specifications and proofs
use crate::refine::*;
use crate::sem::*;
#[allow(unused_imports)] // used only in specifications and proofs
use crate::shape::*;
use crate::simplify::*;
use crate::unroll::*;
#[allow(unused_imports)] // used only in specifications and proofs
use crate::wf::*;
use alloc::vec::Vec;
use vstd::prelude::*;

verus! {

#[derive(Clone, Copy, Debug)]
pub enum Pass {
    /// Bottom-up expression rewriting (`simplify`).
    Simplify,
    /// Constant branches and `Nop` elimination (`fold`).
    FoldBranches,
    /// Unroll innermost loops whose condition plus body has at most
    /// `max_body` nodes (`unroll`).
    Unroll { max_body: u64 },
}

/// Worst-case code growth factor of a pass.
pub open spec fn growth(p: Pass) -> nat {
    match p {
        Pass::Unroll { .. } => 2,
        _ => 1,
    }
}

/// Product of the growth factors of a sequence of passes.
pub open spec fn growth_bound(ps: Seq<Pass>) -> nat
    decreases ps.len(),
{
    if ps.len() == 0 {
        1
    } else {
        growth_bound(ps.drop_last()) * growth(ps.last())
    }
}

pub fn run_pass(pass: Pass, s: Stm, mode: Mode) -> (r: Stm)
    ensures
        equiv(s, r, mode),
        size(r) <= growth(pass) * size(s),
        keeps_wf(s, r),
        keeps_shapes(s, r),
{
    let ghost s0 = s;
    match pass {
        Pass::Simplify => {
            let r = simplify_stm(s, mode);
            proof {
                lemma_lockstep_equiv(s0, r, mode);
                assert(growth(pass) == 1);
            }
            r
        },
        Pass::FoldBranches => {
            let r = fold_stm(s, mode);
            proof {
                lemma_lockstep_equiv(s0, r, mode);
                assert(growth(pass) == 1);
            }
            r
        },
        Pass::Unroll { max_body } => {
            let r = unroll_stm(s, max_body, Ghost(mode));
            proof {
                lemma_sim_equiv(s0, r, mode);
                assert(growth(pass) == 2);
            }
            r
        },
    }
}

/// Step `i` of a trace is correct: it is equivalent to its predecessor,
/// keeps its well-formedness and types, and grows it by at most the
/// pass's factor.
pub open spec fn step_ok(
    passes: Seq<Pass>,
    trace: Seq<Stm>,
    i: int,
    mode: Mode,
) -> bool {
    &&& equiv(trace[i], trace[i + 1], mode)
    &&& keeps_wf(trace[i], trace[i + 1])
    &&& keeps_shapes(trace[i], trace[i + 1])
    &&& size(trace[i + 1]) <= growth(passes[i]) * size(trace[i])
}

/// The first `i` passes together are correct.
pub open spec fn prefix_ok(
    passes: Seq<Pass>,
    trace: Seq<Stm>,
    i: int,
    mode: Mode,
) -> bool {
    &&& equiv(trace[0], trace[i], mode)
    &&& keeps_wf(trace[0], trace[i])
    &&& keeps_shapes(trace[0], trace[i])
    &&& size(trace[i]) <= growth_bound(passes.take(i)) * size(trace[0])
}

/// Run `passes` in order.  `trace[0]` is the input and `trace[i + 1]` the
/// program after `passes[i]`.
pub fn run_pipeline(passes: &[Pass], s: Stm, mode: Mode) -> (trace: Vec<Stm>)
    ensures
        trace.len() == passes.len() + 1,
        trace[0] == s,
        // every step is correct ...
        forall|i: int| 0 <= i < passes.len()
            ==> #[trigger] step_ok(passes@, trace@, i, mode),
        // ... hence so is every prefix of the pipeline
        forall|i: int| 0 <= i < trace.len()
            ==> #[trigger] prefix_ok(passes@, trace@, i, mode),
{
    let ghost s0 = s;
    let mut trace: Vec<Stm> = Vec::new();
    trace.push(copy_stm(&s));
    proof {
        lemma_equiv_refl(s0, mode);
        lemma_keeps_refl(s0);
        lemma_keeps_shapes_refl(s0);
        assert(passes@.take(0) =~= Seq::<Pass>::empty());
        assert(growth_bound(passes@.take(0)) == 1);
        assert(trace@[0] == s0);
        assert(prefix_ok(passes@, trace@, 0, mode));
    }
    let mut cur = s;
    let mut i: usize = 0;
    while i < passes.len()
        invariant
            i <= passes.len(),
            trace.len() == i + 1,
            trace[0] == s0,
            cur == trace[i as int],
            forall|j: int| 0 <= j < i
                ==> #[trigger] step_ok(passes@, trace@, j, mode),
            forall|j: int| 0 <= j <= i
                ==> #[trigger] prefix_ok(passes@, trace@, j, mode),
        decreases passes.len() - i,
    {
        let ghost prev = cur;
        let ghost old = trace@;
        let next = run_pass(passes[i], cur, mode);
        trace.push(copy_stm(&next));
        proof {
            let ii = i as int;
            let new = trace@;
            assert(new == old.push(next));
            let g = growth(passes@[ii]);
            let b = growth_bound(passes@.take(ii));
            assert(prefix_ok(passes@, old, ii, mode));
            lemma_equiv_trans(s0, prev, next, mode);
            lemma_keeps_trans(s0, prev, next);
            lemma_keeps_shapes_trans(s0, prev, next);
            assert(passes@.take(ii + 1).drop_last() =~= passes@.take(ii));
            assert(growth_bound(passes@.take(ii + 1)) == b * g);
            assert(size(next) <= b * g * size(s0)) by (nonlinear_arith)
                requires
                    size(next) <= g * size(prev),
                    size(prev) <= b * size(s0),
                    g >= 0,
            ;
            assert forall|j: int| 0 <= j < ii + 1 implies #[trigger] step_ok(
                passes@,
                new,
                j,
                mode,
            ) by {
                if j < ii {
                    assert(step_ok(passes@, old, j, mode));
                    assert(new[j] == old[j] && new[j + 1] == old[j + 1]);
                } else {
                    assert(new[j] == prev && new[j + 1] == next);
                }
            }
            assert forall|j: int| 0 <= j <= ii + 1 implies #[trigger] prefix_ok(
                passes@,
                new,
                j,
                mode,
            ) by {
                if j <= ii {
                    assert(prefix_ok(passes@, old, j, mode));
                    assert(new[j] == old[j] && new[0] == old[0]);
                } else {
                    assert(new[j] == next);
                }
            }
        }
        cur = next;
        i += 1;
    }
    trace
}

/// Run `passes` and return only the final program.
pub fn optimize(passes: &[Pass], s: Stm, mode: Mode) -> (r: Stm)
    ensures
        equiv(s, r, mode),
        keeps_wf(s, r),
        keeps_shapes(s, r),
        size(r) <= growth_bound(passes@) * size(s),
{
    let ghost s0 = s;
    let mut trace = run_pipeline(passes, s, mode);
    let ghost full = trace@;
    let r = trace.pop().unwrap();
    proof {
        assert(prefix_ok(passes@, full, passes.len() as int, mode));
        assert(r == full[passes.len() as int]);
        assert(passes@.take(passes.len() as int) =~= passes@);
    }
    r
}

} // verus!
