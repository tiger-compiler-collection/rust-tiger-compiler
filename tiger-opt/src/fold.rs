// SPDX-License-Identifier: LicenseRef-MITNC-1.0

//! Branch folding.  An `If` on a constant becomes the branch that it takes, a
//! `While` on `0` becomes `Nop`, and sequences lose their `Nop`s.  Only a
//! constant that fits the width `W` folds.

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

proof fn lemma_seq_nop_left(b: Stm, mode: Mode)
    ensures
        lockstep(Stm::Seq(Box::new(Stm::Nop), Box::new(b)), b, mode),
{
    let p = Stm::Seq(Box::new(Stm::Nop), Box::new(b));
    assert forall|fs: Seq<Fun>, env: Env, f: nat| #[trigger]
        exec(b, env, f, mode, fs) == exec(p, env, f, mode, fs) by {
        assert(exec(Stm::Nop, env, f, mode, fs) == Outcome::Done(env));
    }
}

proof fn lemma_seq_nop_right(a: Stm, mode: Mode)
    ensures
        lockstep(Stm::Seq(Box::new(a), Box::new(Stm::Nop)), a, mode),
{
    let p = Stm::Seq(Box::new(a), Box::new(Stm::Nop));
    assert forall|fs: Seq<Fun>, env: Env, f: nat| #[trigger]
        exec(a, env, f, mode, fs) == exec(p, env, f, mode, fs) by {
        if let Outcome::Done(env1) = exec(a, env, f, mode, fs) {
            assert(exec(Stm::Nop, env1, f, mode, fs) == Outcome::Done(env1));
        }
    }
}

proof fn lemma_if_const(v: i64, a: Stm, b: Stm, mode: Mode)
    requires
        in_range(v as int, mode.width),
    ensures
        lockstep(
            Stm::If(Exp::Const(v), Box::new(a), Box::new(b)),
            if v != 0 {
                a
            } else {
                b
            },
            mode,
        ),
{
    reveal_with_fuel(eval, 2);
    lemma_wrap_id(v as int, mode.width);
}

proof fn lemma_while_false(b: Stm, mode: Mode)
    ensures
        lockstep(Stm::While(Exp::Const(0), Box::new(b)), Stm::Nop, mode),
{
    reveal_with_fuel(eval, 2);
    lemma_wrap_id(0, mode.width);
}

pub fn fold_stm(s: Stm, mode: Mode) -> (r: Stm)
    ensures
        lockstep(s, r, mode),
        size(r) <= size(s),
        keeps_wf(s, r),
        keeps_shapes(s, r),
    decreases s,
{
    match s {
        Stm::Seq(a, b) => {
            let ghost (a0, b0) = (*a, *b);
            let a2 = fold_stm(*a, mode);
            let b2 = fold_stm(*b, mode);
            let ghost mid = Stm::Seq(Box::new(a2), Box::new(b2));
            proof {
                lemma_lockstep_seq(a0, a2, b0, b2, mode);
                lemma_keeps_seq(a0, a2, b0, b2);
                lemma_keeps_seq_part(a2, b2);
                lemma_keeps_shapes_seq(a0, a2, b0, b2);
                lemma_keeps_shapes_seq_part(a2, b2);
            }
            if matches!(a2, Stm::Nop) {
                proof {
                    lemma_seq_nop_left(b2, mode);
                    lemma_lockstep_trans(
                        Stm::Seq(Box::new(a0), Box::new(b0)),
                        mid,
                        b2,
                        mode,
                    );
                    lemma_keeps_trans(
                        Stm::Seq(Box::new(a0), Box::new(b0)),
                        mid,
                        b2,
                    );
                    lemma_keeps_shapes_trans(
                        Stm::Seq(Box::new(a0), Box::new(b0)),
                        mid,
                        b2,
                    );
                }
                b2
            } else if matches!(b2, Stm::Nop) {
                proof {
                    lemma_seq_nop_right(a2, mode);
                    lemma_lockstep_trans(
                        Stm::Seq(Box::new(a0), Box::new(b0)),
                        mid,
                        a2,
                        mode,
                    );
                    lemma_keeps_trans(
                        Stm::Seq(Box::new(a0), Box::new(b0)),
                        mid,
                        a2,
                    );
                    lemma_keeps_shapes_trans(
                        Stm::Seq(Box::new(a0), Box::new(b0)),
                        mid,
                        a2,
                    );
                }
                a2
            } else {
                Stm::Seq(Box::new(a2), Box::new(b2))
            }
        },
        Stm::If(c, a, b) => {
            let ghost (c0, a0, b0) = (c, *a, *b);
            let a2 = fold_stm(*a, mode);
            let b2 = fold_stm(*b, mode);
            proof {
                lemma_exp_equiv_refl(c0, mode);
                lemma_lockstep_if(c0, c0, a0, a2, b0, b2, mode);
                lemma_keeps_if(c0, c0, a0, a2, b0, b2);
                lemma_keeps_shapes_if(c0, c0, a0, a2, b0, b2);
            }
            let foldable = match &c {
                Exp::Const(v) => fits(*v, mode.width),
                _ => false,
            };
            if let (true, Exp::Const(v)) = (foldable, &c) {
                let v = *v;
                proof {
                    lemma_if_const(v, a2, b2, mode);
                }
                let r = if v != 0 { a2 } else { b2 };
                proof {
                    lemma_lockstep_trans(
                        Stm::If(c0, Box::new(a0), Box::new(b0)),
                        Stm::If(c0, Box::new(a2), Box::new(b2)),
                        r,
                        mode,
                    );
                    lemma_keeps_if_branch(c0, a2, b2);
                    lemma_keeps_trans(
                        Stm::If(c0, Box::new(a0), Box::new(b0)),
                        Stm::If(c0, Box::new(a2), Box::new(b2)),
                        r,
                    );
                    lemma_keeps_shapes_if_branch(c0, a2, b2);
                    lemma_keeps_shapes_trans(
                        Stm::If(c0, Box::new(a0), Box::new(b0)),
                        Stm::If(c0, Box::new(a2), Box::new(b2)),
                        r,
                    );
                }
                r
            } else {
                Stm::If(c, Box::new(a2), Box::new(b2))
            }
        },
        Stm::While(c, b) => {
            if matches!(c, Exp::Const(0)) {
                proof {
                    lemma_while_false(*b, mode);
                    lemma_keeps_nop(Stm::While(c, b));
                    lemma_keeps_shapes_nop(Stm::While(c, b));
                }
                Stm::Nop
            } else {
                let ghost b0 = *b;
                let b2 = fold_stm(*b, mode);
                proof {
                    lemma_exp_equiv_refl(c, mode);
                    lemma_lockstep_while(c, c, b0, b2, mode);
                    lemma_keeps_while(c, c, b0, b2);
                    lemma_keeps_shapes_while(c, c, b0, b2);
                }
                Stm::While(c, Box::new(b2))
            }
        },
        other => other,
    }
}

} // verus!
