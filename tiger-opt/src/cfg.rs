//! Verified translation of structured statements to control-flow graphs of
//! basic blocks (`lir::BasicBlock`), one graph for each function.
//!
//! `compile_cfg` builds the blocks, and `lemma_cfg` shows that they run as
//! the statement does.  `theorem_cfg_correct` relates the IR and the graph in
//! the two directions, because they use fuel differently.

use crate::codegen::*;
use crate::ir::*;
#[allow(unused_imports)] // used only in specifications and proofs
use crate::layout::*;
use crate::lir::*;
#[allow(unused_imports)] // used only in specifications and proofs
use crate::sem::*;
#[allow(unused_imports)] // used only in specifications and proofs
use crate::shape::*;
#[allow(unused_imports)] // used only in specifications and proofs
use crate::shape_sound::*;
#[allow(unused_imports)] // used only in specifications and proofs
use alloc::boxed::Box;
use alloc::vec::Vec;
use vstd::prelude::*;

verus! {

// ===== where the code goes ==============================================

/// How many blocks the code for `s` takes.
pub open spec fn nblocks(s: Stm) -> nat
    decreases s,
{
    if straight(s) {
        1
    } else {
        match s {
            Stm::Seq(a, b) => nblocks(*a) + nblocks(*b),
            Stm::If(_, a, b) => 1 + nblocks(*a) + nblocks(*b),
            Stm::While(_, b) => 1 + nblocks(*b),
            _ => 1,
        }
    }
}

/// From every machine state that agrees with a state of the IR in which
/// `cond` is well-typed, the instructions `is` compute `cond` into `o`.
pub open spec fn cond_ok(
    cond: Exp,
    is: Seq<Instr>,
    o: Opd,
    base: Reg,
    mode: Mode,
) -> bool {
    exp_computes(cond, is, o, base, base, mode)
}

/// The blocks `bs` hold code for `s` from block `e` on: it jumps to `next`
/// when `s` finishes, and to `brk[n]` on `Break(n)`.  The temporaries of
/// `s` are the registers below `base`.
pub open spec fn stm_cfg_ok(
    s: Stm,
    bs: Seq<BasicBlock>,
    e: Label,
    next: Label,
    brk: Seq<Label>,
    base: Reg,
    mode: Mode,
) -> bool
    decreases s,
{
    let blk = bs[e as int];
    &&& (e as int) < bs.len()
    &&& if straight(s) {
        blk.term == Term::Br(next) && stm_code_ok(s, blk.instrs@, base, mode)
    } else {
        match s {
            Stm::Seq(a, b) => {
                let m = e as nat + nblocks(*a);
                &&& m <= u32::MAX
                &&& stm_cfg_ok(*a, bs, e, m as Label, brk, base, mode)
                &&& stm_cfg_ok(*b, bs, m as Label, next, brk, base, mode)
            },
            Stm::If(c, a, b) => {
                let (la, lb) = (e as nat + 1, e as nat + 1 + nblocks(*a));
                &&& lb <= u32::MAX
                &&& exp_below(c, base)
                &&& match blk.term {
                    Term::CondBr(o, l1, l2) => {
                        &&& l1 == la as Label
                        &&& l2 == lb as Label
                        &&& cond_ok(c, blk.instrs@, o, base, mode)
                    },
                    _ => false,
                }
                &&& stm_cfg_ok(*a, bs, la as Label, next, brk, base, mode)
                &&& stm_cfg_ok(*b, bs, lb as Label, next, brk, base, mode)
            },
            Stm::While(c, b) => {
                let lb = e as nat + 1;
                // the body jumps back to `e` when it finishes, and its
                // `Break(0)` leaves the loop
                let brk2 = seq![next] + brk;
                &&& lb <= u32::MAX
                &&& exp_below(c, base)
                &&& match blk.term {
                    Term::CondBr(o, l1, l2) => {
                        &&& l1 == lb as Label
                        &&& l2 == next
                        &&& cond_ok(c, blk.instrs@, o, base, mode)
                    },
                    _ => false,
                }
                &&& stm_cfg_ok(*b, bs, lb as Label, e, brk2, base, mode)
            },
            Stm::Break(n) => {
                &&& (n as int) < brk.len()
                &&& blk.instrs@.len() == 0
                &&& blk.term == Term::Br(brk[n as int])
            },
            // the arguments, then a call of function `k`, whose result goes
            // to the register of `d`
            Stm::Call(d, k, a) => match blk.term {
                Term::Call(ld, k2, ov, l) => {
                    &&& ld == ldst_of(d)
                    &&& k2 == k
                    &&& l == next
                    &&& larg_sorts(ov@) == arg_sorts(a)
                    &&& args_computes(a, blk.instrs@, ov@, base, base, mode)
                },
                _ => false,
            },
            _ => false,
        }
    }
}

/// Code at blocks that `bs2` keeps is still there.
pub proof fn lemma_cfg_ok_extend(
    s: Stm,
    bs: Seq<BasicBlock>,
    bs2: Seq<BasicBlock>,
    e: Label,
    next: Label,
    brk: Seq<Label>,
    base: Reg,
    mode: Mode,
)
    requires
        stm_cfg_ok(s, bs, e, next, brk, base, mode),
        bs2.len() >= bs.len(),
        forall|l: int| 0 <= l < bs.len() ==> bs2[l] == bs[l],
    ensures
        stm_cfg_ok(s, bs2, e, next, brk, base, mode),
    decreases s,
{
    assert(bs2[e as int] == bs[e as int]);
    if !straight(s) {
        match s {
            Stm::Seq(a, b) => {
                let m = (e as nat + nblocks(*a)) as Label;
                lemma_cfg_ok_extend(*a, bs, bs2, e, m, brk, base, mode);
                lemma_cfg_ok_extend(*b, bs, bs2, m, next, brk, base, mode);
            },
            Stm::If(_, a, b) => {
                let la = (e as nat + 1) as Label;
                let lb = (e as nat + 1 + nblocks(*a)) as Label;
                lemma_cfg_ok_extend(*a, bs, bs2, la, next, brk, base, mode);
                lemma_cfg_ok_extend(*b, bs, bs2, lb, next, brk, base, mode);
            },
            Stm::While(_, b) => {
                let lb = (e as nat + 1) as Label;
                let brk2 = seq![next] + brk;
                lemma_cfg_ok_extend(*b, bs, bs2, lb, e, brk2, base, mode);
            },
            _ => {},
        }
    }
}

/// Straight-line code never ends by a `break`.
proof fn lemma_straight_no_break(
    s: Stm,
    env: Env,
    f: nat,
    mode: Mode,
    fs: Seq<Fun>,
)
    requires
        straight(s),
    ensures
        !(exec(s, env, f, mode, fs) is Break),
    decreases s,
{
    if let Stm::Seq(a, b) = s {
        lemma_straight_no_break(*a, env, f, mode, fs);
        if let Outcome::Done(env1) = exec(*a, env, f, mode, fs) {
            lemma_straight_no_break(*b, env1, f, mode, fs);
        }
    }
}

/// Code for `s` ends by `Break(n)` only towards an exit it has, `brk[n]`.
/// So a function body or the main statement, whose code has no exits
/// (`brk` is empty), never ends by a `break`: `compile_cfg` fails for a
/// `break` with no loop to leave.
pub proof fn lemma_cfg_breaks(
    s: Stm,
    bs: Seq<BasicBlock>,
    e: Label,
    next: Label,
    brk: Seq<Label>,
    base: Reg,
    mode: Mode,
    env: Env,
    f: nat,
    fs: Seq<Fun>,
)
    requires
        stm_cfg_ok(s, bs, e, next, brk, base, mode),
    ensures
        exec(s, env, f, mode, fs) matches Outcome::Break(n, _) ==> n
            < brk.len(),
    decreases f, s,
{
    if straight(s) {
        lemma_straight_no_break(s, env, f, mode, fs);
        return ;
    }
    match s {
        Stm::Seq(a, b) => {
            let m = (e as nat + nblocks(*a)) as Label;
            lemma_cfg_breaks(*a, bs, e, m, brk, base, mode, env, f, fs);
            if let Outcome::Done(env1) = exec(*a, env, f, mode, fs) {
                lemma_cfg_breaks(*b, bs, m, next, brk, base, mode, env1, f, fs);
            }
        },
        Stm::If(_, a, b) => {
            let la = (e as nat + 1) as Label;
            let lb = (e as nat + 1 + nblocks(*a)) as Label;
            lemma_cfg_breaks(*a, bs, la, next, brk, base, mode, env, f, fs);
            lemma_cfg_breaks(*b, bs, lb, next, brk, base, mode, env, f, fs);
        },
        Stm::While(_, b) => {
            if f > 0 {
                // the body's `Break(0)` leaves the loop, `Break(n + 1)` goes
                // on outwards as `Break(n)`
                let (lb, f1) = ((e as nat + 1) as Label, (f - 1) as nat);
                let brk2 = seq![next] + brk;
                lemma_cfg_breaks(*b, bs, lb, e, brk2, base, mode, env, f1, fs);
                if let Outcome::Done(env1) = exec(*b, env, f1, mode, fs) {
                    lemma_cfg_breaks(
                        s, bs, e, next, brk, base, mode, env1, f1, fs,
                    );
                }
            }
        },
        // `Break(n)` has `n < brk.len()`, and a call ends normally or not
        // at all, never by a `break`
        _ => {},
    }
}

// ===== how the code runs ================================================

/// From block `e` in state `st`, the code gets to block `l` in state `st2`
/// after `k` jumps: with fuel `g >= k`, running from `e` is running from
/// `l` with fuel `g - k`.
pub open spec fn reaches(
    lfs: Seq<LFun>,
    bs: Seq<BasicBlock>,
    e: Label,
    st: LState,
    k: nat,
    l: Label,
    st2: LState,
    w: Width,
) -> bool {
    forall|g: nat|
        g >= k ==> #[trigger] run_cfg(lfs, bs, e, st, g, w) == run_cfg(
            lfs,
            bs,
            l,
            st2,
            (g - k) as nat,
            w,
        )
}

/// From block `e` in state `st`, the code ends with `r` (a fault or an
/// `exit`) given fuel `k` or more.
pub open spec fn ends_after(
    lfs: Seq<LFun>,
    bs: Seq<BasicBlock>,
    e: Label,
    st: LState,
    k: nat,
    r: CRes,
    w: Width,
) -> bool {
    forall|g: nat| g >= k ==> #[trigger] run_cfg(lfs, bs, e, st, g, w) == r
}

/// `r` is the end for want of room for an object, with events that are a
/// prefix of `evs`.
pub open spec fn cres_oom(r: CRes, evs: Seq<Event>) -> bool {
    r matches CRes::OutOfMemory(wd) && prefix(wd.events, evs)
}

/// From block `e` in state `st`, the code runs out of memory given fuel
/// `k` or more, with events that are a prefix of `evs`.
pub open spec fn ooms_after(
    lfs: Seq<LFun>,
    bs: Seq<BasicBlock>,
    e: Label,
    st: LState,
    k: nat,
    evs: Seq<Event>,
    w: Width,
) -> bool {
    forall|g: nat|
        g >= k ==> cres_oom(#[trigger] run_cfg(lfs, bs, e, st, g, w), evs)
}

/// `r` is out of fuel, with events that are a prefix of `evs`.
pub open spec fn ctimeout_within(r: CRes, evs: Seq<Event>) -> bool {
    r matches CRes::Timeout(wd) && prefix(wd.events, evs)
}

/// From block `e` in state `st`, the code runs out of fuel `f` or less,
/// with events that are a prefix of `evs`.
pub open spec fn times_out(
    lfs: Seq<LFun>,
    bs: Seq<BasicBlock>,
    e: Label,
    st: LState,
    f: nat,
    evs: Seq<Event>,
    w: Width,
) -> bool {
    forall|g: nat|
        g <= f ==> ctimeout_within(
            #[trigger] run_cfg(lfs, bs, e, st, g, w),
            evs,
        )
}

/// From block `e` in state `st`, given fuel `k` or more, the code gets past
/// the events `evs`: however it ends, its events extend them (or it has
/// undefined behaviour, which the theorems rule out).
pub open spec fn passes(
    lfs: Seq<LFun>,
    bs: Seq<BasicBlock>,
    e: Label,
    st: LState,
    k: nat,
    evs: Seq<Event>,
    w: Width,
) -> bool {
    forall|g: nat|
        g >= k ==> (#[trigger] run_cfg(lfs, bs, e, st, g, w) is UB || prefix(
            evs,
            cres_events(run_cfg(lfs, bs, e, st, g, w)),
        ))
}

/// The code from block `e`, started in `st`, goes where the IR outcome `o`
/// with fuel `f` says: it reaches `next` (or `brk[n]`) after `k` jumps in
/// state `st2`, faults or exits the same way, in the same world, or runs
/// out of fuel `f` or less with a prefix of the IR's events, and gets past
/// them with fuel `k` or more.
pub open spec fn follows(
    o: Outcome,
    lfs: Seq<LFun>,
    bs: Seq<BasicBlock>,
    e: Label,
    next: Label,
    brk: Seq<Label>,
    st: LState,
    f: nat,
    k: nat,
    st2: LState,
    w: Width,
) -> bool {
    match o {
        Outcome::Done(_) => reaches(lfs, bs, e, st, k, next, st2, w),
        Outcome::Break(n, _) => {
            &&& n < brk.len()
            &&& reaches(lfs, bs, e, st, k, brk[n as int], st2, w)
        },
        Outcome::Fault(x, wd) => {
            ends_after(lfs, bs, e, st, k, CRes::Fault(x, wd), w)
        },
        Outcome::Exit(c, wd) => {
            ends_after(lfs, bs, e, st, k, CRes::Exit(c, wd), w)
        },
        Outcome::Timeout(wd) => {
            &&& times_out(lfs, bs, e, st, f, wd.events, w)
            &&& passes(lfs, bs, e, st, k, wd.events, w)
        },
    }
}

/// When the IR outcome `o` ends normally or by a `break`, the machine
/// state `st2` agrees with its end state, for a heap typing `ht2` that
/// extends `ht`.
pub open spec fn ends_agree(
    o: Outcome,
    st2: LState,
    cert: Cert,
    lits: nat,
    g: Seq<Ty>,
    ht: HeapTys,
    ht2: HeapTys,
    base: Reg,
    w: Width,
) -> bool {
    end_env(o) matches Some(env2) ==> {
        &&& grows(ht, ht2)
        &&& agree(cert, lits, g, ht2, env2, st2, base, w)
    }
}

/// A block that ends in `st1` and jumps: one jump on, at its target.
proof fn lemma_jump(
    lfs: Seq<LFun>,
    bs: Seq<BasicBlock>,
    l: Label,
    st: LState,
    st1: LState,
    w: Width,
)
    requires
        (l as int) < bs.len(),
        run(bs[l as int].instrs@, st, w) == LRes::Ok(st1),
        !(bs[l as int].term is Ret),
        !(bs[l as int].term is Call),
    ensures
        reaches(lfs, bs, l, st, 1, target(bs[l as int].term, st1, w), st1, w),
        run_cfg(lfs, bs, l, st, 0, w) == CRes::Timeout(st1.world),
{
}

proof fn lemma_reaches_trans(
    lfs: Seq<LFun>,
    bs: Seq<BasicBlock>,
    e: Label,
    st: LState,
    k1: nat,
    m: Label,
    st1: LState,
    k2: nat,
    l: Label,
    st2: LState,
    w: Width,
)
    requires
        reaches(lfs, bs, e, st, k1, m, st1, w),
        reaches(lfs, bs, m, st1, k2, l, st2, w),
    ensures
        reaches(lfs, bs, e, st, k1 + k2, l, st2, w),
{
    assert forall|g: nat| g >= k1 + k2 implies #[trigger] run_cfg(
        lfs,
        bs,
        e,
        st,
        g,
        w,
    ) == run_cfg(lfs, bs, l, st2, (g - (k1 + k2)) as nat, w) by {
        let (g1, g2) = ((g - k1) as nat, (g - k1 - k2) as nat);
        assert(run_cfg(lfs, bs, e, st, g, w)
            == run_cfg(lfs, bs, m, st1, g1, w));
        assert(run_cfg(lfs, bs, m, st1, g1, w)
            == run_cfg(lfs, bs, l, st2, g2, w));
    }
}

/// The code from `e` gets to `m` in `k1` jumps, and from there it runs out
/// of fuel `f2` or less with a prefix of `evs`: then it runs out of fuel
/// `f <= f2 + k1` or less from `e`, with a prefix of `evs` too.
proof fn lemma_reaches_timeout(
    lfs: Seq<LFun>,
    bs: Seq<BasicBlock>,
    e: Label,
    st: LState,
    k1: nat,
    m: Label,
    st1: LState,
    f2: nat,
    f: nat,
    evs: Seq<Event>,
    w: Width,
)
    requires
        reaches(lfs, bs, e, st, k1, m, st1, w),
        times_out(lfs, bs, m, st1, f2, evs, w),
        f <= f2 + k1,
    ensures
        times_out(lfs, bs, e, st, f, evs, w),
{
    assert forall|g: nat| g <= f implies ctimeout_within(
        #[trigger] run_cfg(lfs, bs, e, st, g, w),
        evs,
    ) by {
        if g >= k1 {
            // { at `m` with fuel g - k1 <= f2 }
            let g1 = (g - k1) as nat;
            assert(run_cfg(lfs, bs, e, st, g, w)
                == run_cfg(lfs, bs, m, st1, g1, w));
            assert(ctimeout_within(run_cfg(lfs, bs, m, st1, g1, w), evs));
        } else {
            // with k1 it is at `m` with no fuel left, out of fuel with a
            // prefix of evs
            let r1 = run_cfg(lfs, bs, e, st, k1, w);
            assert(r1 == run_cfg(lfs, bs, m, st1, 0, w));
            assert(ctimeout_within(run_cfg(lfs, bs, m, st1, 0, w), evs));
            if !(run_cfg(lfs, bs, e, st, g, w) is Timeout) {
                // a run that ended with g would end the same way with k1
                lemma_run_cfg_mono(lfs, bs, e, st, g, k1, w);
            }
            // { out of fuel with g, with a prefix of what it has with k1 }
            lemma_run_cfg_events_mono(lfs, bs, e, st, g, k1, w);
            let wg = run_cfg(lfs, bs, e, st, g, w)->Timeout_0;
            let w1 = r1->Timeout_0;
            lemma_prefix_trans(wg.events, w1.events, evs);
        }
    }
}

/// The code from `e` gets to `m` in `k1` jumps, and from there it gets
/// past `evs` with fuel `k`: then from `e` it does with fuel `k1 + k`.
proof fn lemma_passes_after(
    lfs: Seq<LFun>,
    bs: Seq<BasicBlock>,
    e: Label,
    st: LState,
    k1: nat,
    m: Label,
    st1: LState,
    k: nat,
    evs: Seq<Event>,
    w: Width,
)
    requires
        reaches(lfs, bs, e, st, k1, m, st1, w),
        passes(lfs, bs, m, st1, k, evs, w),
    ensures
        passes(lfs, bs, e, st, k1 + k, evs, w),
{
    assert forall|g: nat| g >= k1 + k implies (#[trigger] run_cfg(
        lfs,
        bs,
        e,
        st,
        g,
        w,
    ) is UB || prefix(evs, cres_events(run_cfg(lfs, bs, e, st, g, w)))) by {
        let g1 = (g - k1) as nat;
        assert(run_cfg(lfs, bs, e, st, g, w)
            == run_cfg(lfs, bs, m, st1, g1, w));
        assert(run_cfg(lfs, bs, m, st1, g1, w) is UB || prefix(
            evs,
            cres_events(run_cfg(lfs, bs, m, st1, g1, w)),
        ));
    }
}

/// After `k1` jumps from `e` to `m`, the code from `m` ends with `r`; then
/// so does the code from `e`, `k1` jumps later.
proof fn lemma_ends_after(
    lfs: Seq<LFun>,
    bs: Seq<BasicBlock>,
    e: Label,
    st: LState,
    k1: nat,
    m: Label,
    st1: LState,
    k: nat,
    r: CRes,
    w: Width,
)
    requires
        reaches(lfs, bs, e, st, k1, m, st1, w),
        ends_after(lfs, bs, m, st1, k, r, w),
    ensures
        ends_after(lfs, bs, e, st, k1 + k, r, w),
{
    assert forall|g: nat| g >= k1 + k implies #[trigger] run_cfg(
        lfs,
        bs,
        e,
        st,
        g,
        w,
    ) == r by {
        let g1 = (g - k1) as nat;
        assert(run_cfg(lfs, bs, e, st, g, w)
            == run_cfg(lfs, bs, m, st1, g1, w));
        assert(run_cfg(lfs, bs, m, st1, g1, w) == r);
    }
}

/// After `k1` jumps from `e` to `m`, the code from `m` runs out of memory;
/// then so does the code from `e`, `k1` jumps later.
proof fn lemma_ooms_after(
    lfs: Seq<LFun>,
    bs: Seq<BasicBlock>,
    e: Label,
    st: LState,
    k1: nat,
    m: Label,
    st1: LState,
    k: nat,
    evs: Seq<Event>,
    w: Width,
)
    requires
        reaches(lfs, bs, e, st, k1, m, st1, w),
        ooms_after(lfs, bs, m, st1, k, evs, w),
    ensures
        ooms_after(lfs, bs, e, st, k1 + k, evs, w),
{
    assert forall|g: nat| g >= k1 + k implies cres_oom(
        #[trigger] run_cfg(lfs, bs, e, st, g, w),
        evs,
    ) by {
        let g1 = (g - k1) as nat;
        assert(run_cfg(lfs, bs, e, st, g, w)
            == run_cfg(lfs, bs, m, st1, g1, w));
        assert(cres_oom(run_cfg(lfs, bs, m, st1, g1, w), evs));
    }
}

/// Running out of memory with a prefix of `evs` is running out of memory
/// with a prefix of `evs2`, which `evs` is a prefix of.
proof fn lemma_ooms_grow(
    lfs: Seq<LFun>,
    bs: Seq<BasicBlock>,
    e: Label,
    st: LState,
    k: nat,
    evs: Seq<Event>,
    evs2: Seq<Event>,
    w: Width,
)
    requires
        ooms_after(lfs, bs, e, st, k, evs, w),
        prefix(evs, evs2),
    ensures
        ooms_after(lfs, bs, e, st, k, evs2, w),
{
    assert forall|g: nat| g >= k implies cres_oom(
        #[trigger] run_cfg(lfs, bs, e, st, g, w),
        evs2,
    ) by {
        assert(cres_oom(run_cfg(lfs, bs, e, st, g, w), evs));
        let wd = run_cfg(lfs, bs, e, st, g, w)->OutOfMemory_0;
        lemma_prefix_trans(wd.events, evs, evs2);
    }
}

/// After `k1` jumps from `e` to `m`, the code from `m` follows `o`; then
/// the code from `e` follows `o` too, `k1` jumps later, with fuel up to
/// `f <= f2 + k1`.
proof fn lemma_follows_after(
    o: Outcome,
    lfs: Seq<LFun>,
    bs: Seq<BasicBlock>,
    e: Label,
    st: LState,
    k1: nat,
    m: Label,
    st1: LState,
    next: Label,
    brk: Seq<Label>,
    f2: nat,
    f: nat,
    k: nat,
    st2: LState,
    w: Width,
)
    requires
        reaches(lfs, bs, e, st, k1, m, st1, w),
        follows(o, lfs, bs, m, next, brk, st1, f2, k, st2, w),
        f <= f2 + k1,
    ensures
        follows(o, lfs, bs, e, next, brk, st, f, k1 + k, st2, w),
{
    match o {
        Outcome::Done(_) => {
            lemma_reaches_trans(lfs, bs, e, st, k1, m, st1, k, next, st2, w);
        },
        Outcome::Break(n, _) => {
            let l = brk[n as int];
            lemma_reaches_trans(lfs, bs, e, st, k1, m, st1, k, l, st2, w);
        },
        Outcome::Fault(x, wd) => {
            let r = CRes::Fault(x, wd);
            lemma_ends_after(lfs, bs, e, st, k1, m, st1, k, r, w);
        },
        Outcome::Exit(c, wd) => {
            let r = CRes::Exit(c, wd);
            lemma_ends_after(lfs, bs, e, st, k1, m, st1, k, r, w);
        },
        Outcome::Timeout(wd) => {
            let evs = wd.events;
            lemma_reaches_timeout(lfs, bs, e, st, k1, m, st1, f2, f, evs, w);
            lemma_passes_after(lfs, bs, e, st, k1, m, st1, k, evs, w);
        },
    }
}

// ===== functions and calls ==============================================

/// `is` computes the result `x` of a function into the operand `o`, from
/// every machine state that agrees with a state of the IR in which `x` is
/// well-typed.
pub open spec fn result_ok(
    x: Arg,
    is: Seq<Instr>,
    o: LArg,
    base: Reg,
    mode: Mode,
) -> bool {
    let a = Args::Cons(x, Box::new(Args::Nil));
    args_computes(a, is, seq![o], base, base, mode)
}

/// The graph `lf` is code for function `fun`: the code for its body from
/// block `0` on, which goes on to the last block when it finishes, and the
/// last block, which computes the result and returns.  The temporaries of
/// the function, its parameters' among them, are the registers below
/// `lf.base`, and each parameter is bound to the register of its
/// temporary.
pub open spec fn fun_cfg_ok(fun: Fun, lf: LFun, mode: Mode) -> bool {
    let end = nblocks(fun.body);
    let bs = lf.blocks@;
    &&& bs.len() == end + 1
    &&& end <= u32::MAX
    &&& params_below(fun.params@, lf.base)
    &&& lf.params@ == lparams(fun.params@)
    &&& stm_cfg_ok(fun.body, bs, 0, end as Label, Seq::empty(), lf.base, mode)
    &&& bs[end as int].term == Term::Ret
    &&& result_ok(fun.result, bs[end as int].instrs@, lf.result, lf.base, mode)
}

/// The graphs `lfs` are code for the functions `fs`, one each.
pub open spec fn funs_cfg_ok(fs: Seq<Fun>, lfs: Seq<LFun>, mode: Mode) -> bool {
    &&& lfs.len() == fs.len()
    &&& forall|k: int|
        0 <= k < fs.len() ==> #[trigger] fun_cfg_ok(fs[k], lfs[k], mode)
}

/// Block `e` computes `st1` from `st`, then calls `f`, function `k` of
/// `lfs`, on the values `vs`, which are of the sorts of its parameters;
/// the result goes to `d`, and the run goes on at `next`.
pub open spec fn calls_at(
    lfs: Seq<LFun>,
    bs: Seq<BasicBlock>,
    e: Label,
    st: LState,
    st1: LState,
    d: Option<LDst>,
    f: LFun,
    vs: Seq<Val>,
    next: Label,
    w: Width,
) -> bool {
    &&& (e as int) < bs.len()
    &&& run(bs[e as int].instrs@, st, w) == LRes::Ok(st1)
    &&& match bs[e as int].term {
        Term::Call(d2, k, ov, l) => {
            &&& d2 == d
            &&& l == next
            &&& (k as int) < lfs.len()
            &&& lfs[k as int] == f
            &&& larg_sorts(ov@) == ldst_sorts(f.params@)
            &&& larg_vals(ov@, st1, w) == vs
        },
        _ => false,
    }
}

/// How the caller goes on when its call of `f` from `st1`, with fuel
/// `fuel`, ends with `c` (`run_cfg`): when `f` returns, the caller has its
/// registers back, the result goes to `d`, and the run goes on at `next`
/// with the fuel left; any other end of `f` ends the caller too.
pub open spec fn after_ret(
    lfs: Seq<LFun>,
    bs: Seq<BasicBlock>,
    next: Label,
    d: Option<LDst>,
    f: LFun,
    st1: LState,
    c: CRes,
    fuel: nat,
    w: Width,
) -> CRes {
    match c {
        CRes::Ret(sc, left) => {
            let back = after_call(st1, sc.heap, sc.world, sc.room);
            match put(back, d, Some(larg_val(f.result, sc, w))) {
                LRes::Ok(st2) => {
                    run_cfg(lfs, bs, next, st2, after_fuel(left, fuel), w)
                },
                _ => CRes::UB,
            }
        },
        r => r,
    }
}

/// From block `e` in state `st`, the code returns in state `st2` after
/// `k` jumps and calls: with fuel `g >= k`, it returns with `g - k` left.
pub open spec fn rets_after(
    lfs: Seq<LFun>,
    bs: Seq<BasicBlock>,
    e: Label,
    st: LState,
    k: nat,
    st2: LState,
    w: Width,
) -> bool {
    forall|g: nat|
        g >= k ==> #[trigger] run_cfg(lfs, bs, e, st, g, w) == CRes::Ret(
            st2,
            (g - k) as nat,
        )
}

/// A block that calls, unfolded: with no fuel, it is out of fuel after its
/// instructions; with fuel `g > 0`, the callee runs with `g - 1`.
proof fn lemma_call_block(
    lfs: Seq<LFun>,
    bs: Seq<BasicBlock>,
    e: Label,
    st: LState,
    st1: LState,
    d: Option<LDst>,
    f: LFun,
    vs: Seq<Val>,
    next: Label,
    g: nat,
    w: Width,
)
    requires
        calls_at(lfs, bs, e, st, st1, d, f, vs, next, w),
    ensures
        run_cfg(lfs, bs, e, st, 0, w) == CRes::Timeout(st1.world),
        g > 0 ==> run_cfg(lfs, bs, e, st, g, w) == after_ret(
            lfs,
            bs,
            next,
            d,
            f,
            st1,
            run_cfg(lfs, f.blocks@, 0, lentry(f, vs, st1), (g - 1) as nat, w),
            g,
            w,
        ),
{
}

/// The callee returns in `sr` after `k` jumps and calls, and its result
/// goes to `d` in `st2`: then the call gets to `next` in `st2`, one unit
/// of fuel later.
proof fn lemma_call_rets(
    lfs: Seq<LFun>,
    bs: Seq<BasicBlock>,
    e: Label,
    st: LState,
    st1: LState,
    d: Option<LDst>,
    f: LFun,
    vs: Seq<Val>,
    next: Label,
    k: nat,
    sr: LState,
    st2: LState,
    w: Width,
)
    requires
        calls_at(lfs, bs, e, st, st1, d, f, vs, next, w),
        rets_after(lfs, f.blocks@, 0, lentry(f, vs, st1), k, sr, w),
        put(
            after_call(st1, sr.heap, sr.world, sr.room),
            d,
            Some(larg_val(f.result, sr, w)),
        ) == LRes::Ok(st2),
    ensures
        reaches(lfs, bs, e, st, k + 1, next, st2, w),
{
    let entry = lentry(f, vs, st1);
    assert forall|g: nat| g >= k + 1 implies #[trigger] run_cfg(
        lfs,
        bs,
        e,
        st,
        g,
        w,
    ) == run_cfg(lfs, bs, next, st2, (g - (k + 1)) as nat, w) by {
        lemma_call_block(lfs, bs, e, st, st1, d, f, vs, next, g, w);
        let left = (g - 1 - k) as nat;
        assert(run_cfg(lfs, f.blocks@, 0, entry, (g - 1) as nat, w)
            == CRes::Ret(sr, left));
    }
}

/// The callee ends with `r`, which is not a return, given fuel `k` or
/// more: then so does the call, given one unit more.
proof fn lemma_call_ends(
    lfs: Seq<LFun>,
    bs: Seq<BasicBlock>,
    e: Label,
    st: LState,
    st1: LState,
    d: Option<LDst>,
    f: LFun,
    vs: Seq<Val>,
    next: Label,
    k: nat,
    r: CRes,
    w: Width,
)
    requires
        calls_at(lfs, bs, e, st, st1, d, f, vs, next, w),
        ends_after(lfs, f.blocks@, 0, lentry(f, vs, st1), k, r, w),
        !(r is Ret),
    ensures
        ends_after(lfs, bs, e, st, k + 1, r, w),
{
    let entry = lentry(f, vs, st1);
    assert forall|g: nat| g >= k + 1 implies #[trigger] run_cfg(
        lfs,
        bs,
        e,
        st,
        g,
        w,
    ) == r by {
        lemma_call_block(lfs, bs, e, st, st1, d, f, vs, next, g, w);
        assert(run_cfg(lfs, f.blocks@, 0, entry, (g - 1) as nat, w) == r);
    }
}

/// The callee runs out of memory given fuel `k` or more: then so does the
/// call, given one unit more.
proof fn lemma_call_ooms(
    lfs: Seq<LFun>,
    bs: Seq<BasicBlock>,
    e: Label,
    st: LState,
    st1: LState,
    d: Option<LDst>,
    f: LFun,
    vs: Seq<Val>,
    next: Label,
    k: nat,
    evs: Seq<Event>,
    w: Width,
)
    requires
        calls_at(lfs, bs, e, st, st1, d, f, vs, next, w),
        ooms_after(lfs, f.blocks@, 0, lentry(f, vs, st1), k, evs, w),
    ensures
        ooms_after(lfs, bs, e, st, k + 1, evs, w),
{
    let entry = lentry(f, vs, st1);
    assert forall|g: nat| g >= k + 1 implies cres_oom(
        #[trigger] run_cfg(lfs, bs, e, st, g, w),
        evs,
    ) by {
        lemma_call_block(lfs, bs, e, st, st1, d, f, vs, next, g, w);
        let g1 = (g - 1) as nat;
        assert(cres_oom(run_cfg(lfs, f.blocks@, 0, entry, g1, w), evs));
    }
}

/// The callee runs out of fuel `f1` or less with a prefix of `evs`, and
/// gets past them given fuel `k` or more, and the caller's events at the
/// call are a prefix of `evs`: then the call runs out of fuel `f1 + 1` or
/// less with a prefix of `evs`, and gets past them given `k + 1` or more.
/// What the caller does after a return only adds events.
proof fn lemma_call_times_out(
    lfs: Seq<LFun>,
    bs: Seq<BasicBlock>,
    e: Label,
    st: LState,
    st1: LState,
    d: Option<LDst>,
    f: LFun,
    vs: Seq<Val>,
    next: Label,
    f1: nat,
    k: nat,
    evs: Seq<Event>,
    w: Width,
)
    requires
        calls_at(lfs, bs, e, st, st1, d, f, vs, next, w),
        times_out(lfs, f.blocks@, 0, lentry(f, vs, st1), f1, evs, w),
        passes(lfs, f.blocks@, 0, lentry(f, vs, st1), k, evs, w),
        prefix(st1.world.events, evs),
    ensures
        times_out(lfs, bs, e, st, f1 + 1, evs, w),
        passes(lfs, bs, e, st, k + 1, evs, w),
{
    let entry = lentry(f, vs, st1);
    assert forall|g: nat| g <= f1 + 1 implies ctimeout_within(
        #[trigger] run_cfg(lfs, bs, e, st, g, w),
        evs,
    ) by {
        lemma_call_block(lfs, bs, e, st, st1, d, f, vs, next, g, w);
        if g > 0 {
            let g1 = (g - 1) as nat;
            let c = run_cfg(lfs, f.blocks@, 0, entry, g1, w);
            assert(ctimeout_within(c, evs));
        }
    }
    assert forall|g: nat| g >= k + 1 implies (#[trigger] run_cfg(
        lfs,
        bs,
        e,
        st,
        g,
        w,
    ) is UB || prefix(evs, cres_events(run_cfg(lfs, bs, e, st, g, w)))) by {
        lemma_call_block(lfs, bs, e, st, st1, d, f, vs, next, g, w);
        let c = run_cfg(lfs, f.blocks@, 0, entry, (g - 1) as nat, w);
        assert(c is UB || prefix(evs, cres_events(c)));
        if let CRes::Ret(sc, left) = c {
            // { the callee got past evs; the caller only adds to them }
            let back = after_call(st1, sc.heap, sc.world, sc.room);
            let res = Some(larg_val(f.result, sc, w));
            lemma_put_world(back, d, res);
            if let LRes::Ok(st2) = put(back, d, res) {
                let g2 = after_fuel(left, g);
                let rest = run_cfg(lfs, bs, next, st2, g2, w);
                lemma_run_cfg_events(lfs, bs, next, st2, g2, w);
                if !(rest is UB) {
                    lemma_prefix_trans(evs, sc.world.events, cres_events(rest));
                }
            }
        }
    }
}

/// Every register of `st`, integer or pointer, reads as the temporary of
/// the same number in `env`.
pub open spec fn regs_match(env: Env, st: LState, w: Width) -> bool {
    &&& forall|r: Reg| #[trigger] read_reg(st, r, w) == read_temp(env, r, w)
    &&& forall|r: Reg| #[trigger] read_preg(st, r) == read_ptr(env, r)
}

/// Binding the parameters and their registers to the same values keeps
/// every register reading as its temporary.
proof fn lemma_bind_match(
    ps: Seq<Dst>,
    vs: Seq<Val>,
    env: Env,
    st: LState,
    w: Width,
)
    requires
        regs_match(env, st, w),
    ensures
        regs_match(bind(ps, vs, env), lbind(lparams(ps), vs, st), w),
    decreases ps.len(),
{
    if ps.len() > 0 && vs.len() > 0 {
        reveal(set_temp);
        reveal(set_reg);
        reveal(set_preg);
        let env1 = assign(env, ps[0], vs[0]);
        let st1 = lassign(st, lparam(ps[0]), vs[0]);
        assert forall|r: Reg| #[trigger] read_reg(st1, r, w) == read_temp(
            env1,
            r,
            w,
        ) by {
            assert(read_reg(st, r, w) == read_temp(env, r, w));
        }
        assert forall|r: Reg| #[trigger] read_preg(st1, r) == read_ptr(
            env1,
            r,
        ) by {
            assert(read_preg(st, r) == read_ptr(env, r));
        }
        assert(lparams(ps).drop_first() =~= lparams(ps.drop_first()));
        lemma_bind_match(ps.drop_first(), vs.drop_first(), env1, st1, w);
    }
}

/// A call starts in states that agree, whatever the callee's scratch
/// base: on both sides the parameters are bound to the arguments and no
/// other temporary or register is set, and the memory and the heap, the
/// world and the room are the caller's.
proof fn lemma_entry_agree(
    fun: Fun,
    ft: FunTys,
    lf: LFun,
    vs: Seq<Val>,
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
        fun_ok(fun, ft, c, lits),
        lf.params@ == lparams(fun.params@),
        vals_have(ht, vs, ft.params@),
        agree(c, lits, g, ht, env, st, base, w),
    ensures
        agree(
            c,
            lits,
            ft.ptrs@,
            ht,
            entry(fun, vs, env),
            lentry(lf, vs, st),
            lf.base,
            w,
        ),
{
    let (env0, st0) = (start(env), fresh_regs(st));
    assert forall|r: Reg| #[trigger] read_reg(st0, r, w) == read_temp(
        env0,
        r,
        w,
    ) by {}
    assert forall|r: Reg| #[trigger] read_preg(st0, r) == read_ptr(
        env0,
        r,
    ) by {}
    lemma_bind_match(fun.params@, vs, env0, st0, w);
    lemma_entry_has(fun, ft, vs, env, c, lits, ht);
    lemma_entry_world(fun, vs, env);
    lemma_lentry_frame(lf, vs, st);
    let (env1, st1) = (entry(fun, vs, env), lentry(lf, vs, st));
    assert forall|r: Reg| r < lf.base implies #[trigger] read_reg(st1, r, w)
        == read_temp(env1, r, w) by {}
    assert forall|r: Reg| r < lf.base implies #[trigger] read_preg(st1, r)
        == read_ptr(env1, r) by {}
}

/// A call returns to states that agree: the caller's temporaries and
/// registers as they were, with the callee's memory, heap, world and room
/// (`lemma_agree_after`), and then the result, a value of the type `rt`
/// that `d` takes, assigned to `d` on both sides.  On the machine the
/// assignment is defined, as the result has the sort of `d`.
proof fn lemma_return_agree(
    d: Option<Dst>,
    v: Val,
    rt: Ty,
    c: Cert,
    lits: nat,
    g: Seq<Ty>,
    ht: HeapTys,
    ht1: HeapTys,
    env: Env,
    st: LState,
    g1: Seq<Ty>,
    env1: Env,
    sr: LState,
    base: Reg,
    base1: Reg,
    w: Width,
)
    requires
        agree(c, lits, g, ht, env, st, base, w),
        agree(c, lits, g1, ht1, env1, sr, base1, w),
        grows(ht, ht1),
        dst_has(d, Some(rt), g),
        val_has(ht1, v, rt),
    ensures
        ({
            let back = after_call(st, sr.heap, sr.world, sr.room);
            let env2 = give(after(env, env1.mem, env1.world), d, Some(v));
            put(back, ldst_of(d), Some(v)) matches LRes::Ok(st2) && agree(
                c,
                lits,
                g,
                ht1,
                env2,
                st2,
                base,
                w,
            )
        }),
{
    let back = after(env, env1.mem, env1.world);
    let sback = after_call(st, sr.heap, sr.world, sr.room);
    // { the caller's temporaries, with the callee's memory }
    lemma_temps_grows(ht, ht1, env, g);
    lemma_temps_same(ht1, env, back, g);
    let (m1, h1, wd, room) = (env1.mem, sr.heap, env1.world, sr.room);
    lemma_agree_after(c, lits, g, ht, ht1, env, st, m1, h1, wd, room, base, w);
    // { then the result, in d }
    match d {
        Some(Dst::Int(t)) => {
            lemma_agree_set(c, lits, g, ht1, back, sback, t, v->Int_0, base, w);
        },
        Some(Dst::Ptr(x)) => {
            let p = v->Ptr_0;
            lemma_agree_set_ptr(c, lits, g, ht1, back, sback, x, p, base, w);
        },
        None => {},
    }
}

/// The registers of a function's parameters have the sorts of the
/// parameters' types.
proof fn lemma_param_sorts(fun: Fun, ft: FunTys, c: Cert, n: nat)
    requires
        fun_ok(fun, ft, c, n),
    ensures
        ldst_sorts(lparams(fun.params@)) == ty_sorts(ft.params@),
{
    let (ps, ts) = (fun.params@, ft.params@);
    assert forall|i: int| 0 <= i < ps.len() implies #[trigger] ldst_sorts(
        lparams(ps),
    )[i] == ty_sorts(ts)[i] by {
        assert(dst_ty(ps[i], ft.ptrs@) == Some(ts[i]));
    }
    assert(ldst_sorts(lparams(ps)) =~= ty_sorts(ts));
}

/// The callee's body has ended normally in `env1`, and its code has got to
/// the last block in `sb` after `kb` jumps and calls.  The last block
/// computes the result and returns, and the caller gets to `next` in a
/// state `st2` that agrees with the IR's; or the result faults, on both
/// sides.
proof fn lemma_call_done(
    d: Option<Dst>,
    fun: Fun,
    ft: FunTys,
    lf: LFun,
    vs: Seq<Val>,
    lfs: Seq<LFun>,
    bs: Seq<BasicBlock>,
    e: Label,
    next: Label,
    base: Reg,
    mode: Mode,
    cert: Cert,
    lits: nat,
    g: Seq<Ty>,
    ht: HeapTys,
    env: Env,
    st: LState,
    st1: LState,
    env1: Env,
    kb: nat,
    sb: LState,
    htb: HeapTys,
) -> (st2: LState)
    requires
        calls_at(lfs, bs, e, st, st1, ldst_of(d), lf, vs, next, mode.width),
        fun_ok(fun, ft, cert, lits),
        fun_cfg_ok(fun, lf, mode),
        dst_has(d, Some(ft.result), g),
        agree(cert, lits, g, ht, env, st1, base, mode.width),
        reaches(
            lfs,
            lf.blocks@,
            0,
            lentry(lf, vs, st1),
            kb,
            nblocks(fun.body) as Label,
            sb,
            mode.width,
        ),
        grows(ht, htb),
        agree(cert, lits, ft.ptrs@, htb, env1, sb, lf.base, mode.width),
    ensures
        returned(fun, env, d, env1, mode) matches Outcome::Done(env2) ==> {
            &&& reaches(lfs, bs, e, st, kb + 1, next, st2, mode.width)
            &&& agree(cert, lits, g, htb, env2, st2, base, mode.width)
        },
        returned(fun, env, d, env1, mode) matches Outcome::Fault(x, wd)
            ==> ends_after(
            lfs,
            bs,
            e,
            st,
            kb + 1,
            CRes::Fault(x, wd),
            mode.width,
        ),
{
    let w = mode.width;
    let (lbs, end) = (lf.blocks@, nblocks(fun.body) as Label);
    let (x, ir, g1) = (fun.result, lbs[end as int].instrs@, ft.ptrs@);
    let ra = Args::Cons(x, Box::new(Args::Nil));
    let st0 = lentry(lf, vs, st1);
    let ld = ldst_of(d);
    // { the result is well-typed, so the last block computes it }
    let rts = seq![ft.result];
    assert(rts.drop_first() =~= Seq::<Ty>::empty());
    assert(args_have(Args::Nil, rts.drop_first(), cert, lits, g1));
    lemma_args_ok(ra, rts, cert, lits, g1);
    let rv = eval_args(ra, env1, mode);
    assert(args_run(ir, sb, seq![lf.result], rv, lf.base, w));
    reveal(eval_args);
    lemma_arg_has(x, ft.result, cert, lits, g1, htb, env1, mode);
    match eval_arg(x, env1, mode) {
        VEv::Err(xf) => {
            // the last block faults, as the IR's result does
            let r = CRes::Fault(xf, env1.world);
            assert forall|g2: nat| g2 >= kb implies #[trigger] run_cfg(
                lfs,
                lbs,
                0,
                st0,
                g2,
                w,
            ) == r by {
                let left = (g2 - kb) as nat;
                assert(run_cfg(lfs, lbs, 0, st0, g2, w)
                    == run_cfg(lfs, lbs, end, sb, left, w));
            }
            lemma_call_ends(lfs, bs, e, st, st1, ld, lf, vs, next, kb, r, w);
            st
        },
        VEv::Val(v) => {
            // { the last block leaves v in lf.result, and returns }
            assert(eval_args(Args::Nil, env1, mode) == Evs::Vals(Seq::empty()));
            assert(seq![v] + Seq::<Val>::empty() =~= seq![v]);
            assert(eval_args(ra, env1, mode) == Evs::Vals(seq![v]));
            let sr = run(ir, sb, w)->Ok_0;
            assert(larg_vals(seq![lf.result], sr, w)[0] == larg_val(
                lf.result,
                sr,
                w,
            ));
            lemma_agree_same(cert, lits, g1, htb, env1, sb, sr, lf.base, w);
            assert forall|g2: nat| g2 >= kb implies #[trigger] run_cfg(
                lfs,
                lbs,
                0,
                st0,
                g2,
                w,
            ) == CRes::Ret(sr, (g2 - kb) as nat) by {
                let left = (g2 - kb) as nat;
                assert(run_cfg(lfs, lbs, 0, st0, g2, w)
                    == run_cfg(lfs, lbs, end, sb, left, w));
            }
            // { back in the caller, with v in d }
            lemma_return_agree(
                d,
                v,
                ft.result,
                cert,
                lits,
                g,
                ht,
                htb,
                env,
                st1,
                g1,
                env1,
                sr,
                base,
                lf.base,
                w,
            );
            let back = after_call(st1, sr.heap, sr.world, sr.room);
            let st2 = put(back, ld, Some(v))->Ok_0;
            lemma_call_rets(
                lfs, bs, e, st, st1, ld, lf, vs, next, kb, sr, st2, w,
            );
            st2
        },
    }
}

/// **Blocks that hold code for `s` run as `s` does**: from a machine state
/// that agrees with the IR's, the run from `e` follows the IR's outcome
/// with fuel `f` (`follows`), and ends, if the IR's run ends normally or by
/// a `break`, in a state that agrees with the IR's (`ends_agree`).  Or, if
/// the result's last part is `true`, it runs out of memory after a number
/// of jumps, with a prefix of the IR's events (`ooms_after`).  The result
/// is the number of jumps, the state in which the code reaches `next` or
/// `brk[n]`, the heap typing it agrees for, and whether it ran out of
/// memory.
pub proof fn lemma_cfg(
    s: Stm,
    lfs: Seq<LFun>,
    bs: Seq<BasicBlock>,
    e: Label,
    next: Label,
    brk: Seq<Label>,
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
) -> (r: (nat, LState, HeapTys, bool))
    requires
        stm_cfg_ok(s, bs, e, next, brk, base, mode),
        stm_ok(s, cert, lits, g),
        agree(cert, lits, g, ht, env, st, base, mode.width),
        funs_have(fs, cert, lits),
        funs_cfg_ok(fs, lfs, mode),
    ensures
        r.3 ==> ooms_after(
            lfs,
            bs,
            e,
            st,
            r.0,
            events_of(exec(s, env, f, mode, fs)),
            mode.width,
        ),
        !r.3 ==> follows(
            exec(s, env, f, mode, fs),
            lfs,
            bs,
            e,
            next,
            brk,
            st,
            f,
            r.0,
            r.1,
            mode.width,
        ),
        !r.3 ==> ends_agree(
            exec(s, env, f, mode, fs),
            r.1,
            cert,
            lits,
            g,
            ht,
            r.2,
            base,
            mode.width,
        ),
    decreases f, s, 1nat,
{
    let w = mode.width;
    let blk = bs[e as int];
    if straight(s) {
        // one block, then a jump to `next`
        assert(stm_code_ok_at(
            s, blk.instrs@, base, mode, cert, lits, g, ht, env, st, f, fs,
        ));
        if run(blk.instrs@, st, w) is OutOfMemory {
            // out of memory in the block, whatever the fuel
            return (0, st, ht, true);
        }
        if let Outcome::Done(env2) = exec(s, env, f, mode, fs) {
            let st2 = run(blk.instrs@, st, w)->Ok_0;
            let ht2 = choose|ht2: HeapTys|
                grows(ht, ht2) && agree(cert, lits, g, ht2, env2, st2, base, w);
            lemma_jump(lfs, bs, e, st, st2, w);
            return (1, st2, ht2, false);
        }
        return (0, st, ht, false);
    }
    match s {
        Stm::Seq(a, b) => {
            let m = (e as nat + nblocks(*a)) as Label;
            let (ka, sa, hta, oa) = lemma_cfg(
                *a,
                lfs,
                bs,
                e,
                m,
                brk,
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
            );
            let o1 = exec(*a, env, f, mode, fs);
            if oa {
                // out of memory in `a`, with a prefix of a's events, which
                // lead to those of `a; b`
                if let Outcome::Done(env1) = o1 {
                    let o2 = exec(*b, env1, f, mode, fs);
                    lemma_events_grow(*b, env1, f, mode, fs);
                    let (ev1, ev2) = (events_of(o1), events_of(o2));
                    lemma_ooms_grow(lfs, bs, e, st, ka, ev1, ev2, w);
                }
                return (ka, sa, hta, true);
            }
            if let Outcome::Done(env1) = o1 {
                // { at `m` in sa, which agrees with env1 }; then `b`
                let (kb, sb, htb, ob) = lemma_cfg(
                    *b,
                    lfs,
                    bs,
                    m,
                    next,
                    brk,
                    base,
                    mode,
                    cert,
                    lits,
                    g,
                    hta,
                    env1,
                    sa,
                    f,
                    fs,
                );
                let o = exec(*b, env1, f, mode, fs);
                if ob {
                    // out of memory in `b`
                    let ev = events_of(o);
                    lemma_ooms_after(lfs, bs, e, st, ka, m, sa, kb, ev, w);
                    return (ka + kb, sb, htb, true);
                }
                lemma_follows_after(
                    o,
                    lfs,
                    bs,
                    e,
                    st,
                    ka,
                    m,
                    sa,
                    next,
                    brk,
                    f,
                    f,
                    kb,
                    sb,
                    w,
                );
                if end_env(o) is Some {
                    lemma_grows_trans(ht, hta, htb);
                }
                (ka + kb, sb, htb, false)
            } else {
                // a `break`, a fault, an `exit` or a timeout in `a` ends the
                // sequence
                (ka, sa, hta, false)
            }
        },
        Stm::If(cond, a, b) => {
            let (ic, o) = (blk.instrs@, blk.term->CondBr_0);
            assert(computes(ic, st, o, eval(cond, env, mode), base, w));
            if let Ev::Val(v) = eval(cond, env, mode) {
                // { o = v, agree(env, st1) }; then the branch taken
                let st1 = run(blk.instrs@, st, w)->Ok_0;
                lemma_agree_same(cert, lits, g, ht, env, st, st1, base, w);
                lemma_jump(lfs, bs, e, st, st1, w);
                let (sub, l) = if v != 0 {
                    (*a, (e as nat + 1) as Label)
                } else {
                    (*b, (e as nat + 1 + nblocks(*a)) as Label)
                };
                let (k, st2, ht2, osub) = lemma_cfg(
                    sub,
                    lfs,
                    bs,
                    l,
                    next,
                    brk,
                    base,
                    mode,
                    cert,
                    lits,
                    g,
                    ht,
                    env,
                    st1,
                    f,
                    fs,
                );
                let ob = exec(sub, env, f, mode, fs);
                if osub {
                    // out of memory in the branch
                    let ev = events_of(ob);
                    lemma_ooms_after(lfs, bs, e, st, 1, l, st1, k, ev, w);
                    return (1 + k, st2, ht2, true);
                }
                lemma_follows_after(
                    ob,
                    lfs,
                    bs,
                    e,
                    st,
                    1,
                    l,
                    st1,
                    next,
                    brk,
                    f,
                    f,
                    k,
                    st2,
                    w,
                );
                (1 + k, st2, ht2, false)
            } else {
                // the condition faults
                (0, st, ht, false)
            }
        },
        Stm::While(cond, b) => {
            let (ic, o) = (blk.instrs@, blk.term->CondBr_0);
            let lb = (e as nat + 1) as Label;
            let brk2 = seq![next] + brk;
            assert(computes(ic, st, o, eval(cond, env, mode), base, w));
            if let Ev::Val(v) = eval(cond, env, mode) {
                let st1 = run(blk.instrs@, st, w)->Ok_0;
                lemma_agree_same(cert, lits, g, ht, env, st, st1, base, w);
                lemma_jump(lfs, bs, e, st, st1, w);
                assert(grows(ht, ht));
                if v == 0 {
                    // the loop ends in st1
                    return (1, st1, ht, false);
                }
                if f == 0 {
                    // out of fuel here, in env's world, as the IR; and
                    // from here on, every run gets past its events
                    let ev = env.world.events;
                    assert(ctimeout_within(run_cfg(lfs, bs, e, st, 0, w), ev));
                    assert forall|g: nat| g >= 0 implies (#[trigger] run_cfg(
                        lfs,
                        bs,
                        e,
                        st,
                        g,
                        w,
                    ) is UB || prefix(
                        env.world.events,
                        cres_events(run_cfg(lfs, bs, e, st, g, w)),
                    )) by {
                        lemma_run_cfg_events(lfs, bs, e, st, g, w);
                    }
                    return (0, st, ht, false);
                }
                // { at the body, in st1 }
                let f1 = (f - 1) as nat;
                let (kb, sb, htb, oom) = lemma_cfg(
                    *b,
                    lfs,
                    bs,
                    lb,
                    e,
                    brk2,
                    base,
                    mode,
                    cert,
                    lits,
                    g,
                    ht,
                    env,
                    st1,
                    f1,
                    fs,
                );
                let ob = exec(*b, env, f1, mode, fs);
                if oom {
                    // out of memory in the body, with a prefix of its
                    // events, which lead to the loop's
                    let ev = events_of(ob);
                    lemma_ooms_after(lfs, bs, e, st, 1, lb, st1, kb, ev, w);
                    if let Outcome::Done(env1) = ob {
                        let or = exec(s, env1, f1, mode, fs);
                        lemma_events_grow(s, env1, f1, mode, fs);
                        let ev2 = events_of(or);
                        lemma_ooms_grow(lfs, bs, e, st, 1 + kb, ev, ev2, w);
                    }
                    return (1 + kb, sb, htb, true);
                }
                match ob {
                    Outcome::Done(env1) => {
                        // { back at `e`, in sb }; then the rest of the loop
                        lemma_reaches_trans(
                            lfs,
                            bs,
                            e,
                            st,
                            1,
                            lb,
                            st1,
                            kb,
                            e,
                            sb,
                            w,
                        );
                        let (kr, sr, htr, orest) = lemma_cfg(
                            s,
                            lfs,
                            bs,
                            e,
                            next,
                            brk,
                            base,
                            mode,
                            cert,
                            lits,
                            g,
                            htb,
                            env1,
                            sb,
                            f1,
                            fs,
                        );
                        let or = exec(s, env1, f1, mode, fs);
                        if orest {
                            // out of memory in the rest of the loop
                            let ev = events_of(or);
                            let k1 = 1 + kb;
                            lemma_ooms_after(
                                lfs, bs, e, st, k1, e, sb, kr, ev, w,
                            );
                            return (1 + kb + kr, sr, htr, true);
                        }
                        lemma_follows_after(
                            or,
                            lfs,
                            bs,
                            e,
                            st,
                            1 + kb,
                            e,
                            sb,
                            next,
                            brk,
                            f1,
                            f,
                            kr,
                            sr,
                            w,
                        );
                        if end_env(or) is Some {
                            lemma_grows_trans(ht, htb, htr);
                        }
                        (1 + kb + kr, sr, htr, false)
                    },
                    Outcome::Break(n, _) => {
                        // `Break(0)` jumps to `next`, `Break(n + 1)` to
                        // `brk[n]`
                        let l = brk2[n as int];
                        lemma_reaches_trans(
                            lfs,
                            bs,
                            e,
                            st,
                            1,
                            lb,
                            st1,
                            kb,
                            l,
                            sb,
                            w,
                        );
                        (1 + kb, sb, htb, false)
                    },
                    _ => {
                        lemma_follows_after(
                            ob,
                            lfs,
                            bs,
                            e,
                            st,
                            1,
                            lb,
                            st1,
                            e,
                            brk2,
                            f1,
                            f,
                            kb,
                            sb,
                            w,
                        );
                        (1 + kb, sb, htb, false)
                    },
                }
            } else {
                (0, st, ht, false)
            }
        },
        Stm::Break(_) => {
            // an empty block that jumps to `brk[n]`
            assert(run(blk.instrs@, st, w) == LRes::Ok(st));
            assert(grows(ht, ht));
            lemma_jump(lfs, bs, e, st, st, w);
            (1, st, ht, false)
        },
        Stm::Call(_, _, _) => lemma_cfg_call(
            s,
            lfs,
            bs,
            e,
            next,
            brk,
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
        _ => (0, st, ht, false),
    }
}

/// `lemma_cfg` for a call of a Tiger function: the block computes the
/// arguments and calls the function's graph, which runs as the body does,
/// with a unit of fuel less (so the proof recurses on the fuel, as `exec`
/// does), then returns to `next`.  A fault, an `exit`, a timeout or want
/// of room in the callee ends the caller the same way, a unit of fuel
/// later.
proof fn lemma_cfg_call(
    s: Stm,
    lfs: Seq<LFun>,
    bs: Seq<BasicBlock>,
    e: Label,
    next: Label,
    brk: Seq<Label>,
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
) -> (r: (nat, LState, HeapTys, bool))
    requires
        s is Call,
        stm_cfg_ok(s, bs, e, next, brk, base, mode),
        stm_ok(s, cert, lits, g),
        agree(cert, lits, g, ht, env, st, base, mode.width),
        funs_have(fs, cert, lits),
        funs_cfg_ok(fs, lfs, mode),
    ensures
        r.3 ==> ooms_after(
            lfs,
            bs,
            e,
            st,
            r.0,
            events_of(exec(s, env, f, mode, fs)),
            mode.width,
        ),
        !r.3 ==> follows(
            exec(s, env, f, mode, fs),
            lfs,
            bs,
            e,
            next,
            brk,
            st,
            f,
            r.0,
            r.1,
            mode.width,
        ),
        !r.3 ==> ends_agree(
            exec(s, env, f, mode, fs),
            r.1,
            cert,
            lits,
            g,
            ht,
            r.2,
            base,
            mode.width,
        ),
    decreases f, s, 0nat,
{
    let w = mode.width;
    let blk = bs[e as int];
    match s {
        Stm::Call(d, k, a) => {
            let (ia, ov) = (blk.instrs@, blk.term->Call_2);
            let (fun, ft) = (fs[k as int], cert.funs@[k as int]);
            let lf = lfs[k as int];
            assert(fun_ok(fun, ft, cert, lits));
            assert(fun_cfg_ok(fun, lf, mode));
            // { the arguments are well-typed, of the parameters' sorts }
            lemma_args_ok(a, ft.params@, cert, lits, g);
            lemma_param_sorts(fun, ft, cert, lits);
            assert(args_run(ia, st, ov@, eval_args(a, env, mode), base, w));
            let o = exec(s, env, f, mode, fs);
            if let Evs::Err(x) = eval_args(a, env, mode) {
                // the arguments fault, whatever the fuel
                let r = CRes::Fault(x, env.world);
                assert forall|g2: nat| g2 >= 0 implies #[trigger] run_cfg(
                    lfs,
                    bs,
                    e,
                    st,
                    g2,
                    w,
                ) == r by {}
                return (0, st, ht, false);
            }
            let vs = eval_args(a, env, mode)->Vals_0;
            let st1 = run(ia, st, w)->Ok_0;
            let ld = ldst_of(d);
            lemma_agree_same(cert, lits, g, ht, env, st, st1, base, w);
            assert(calls_at(lfs, bs, e, st, st1, ld, lf, vs, next, w));
            lemma_call_block(lfs, bs, e, st, st1, ld, lf, vs, next, 0, w);
            if f == 0 {
                // out of fuel at the call, in env's world, as the IR; and
                // from here on, every run gets past its events
                let ev = env.world.events;
                assert(ctimeout_within(run_cfg(lfs, bs, e, st, 0, w), ev));
                assert forall|g2: nat| g2 >= 0 implies (#[trigger] run_cfg(
                    lfs,
                    bs,
                    e,
                    st,
                    g2,
                    w,
                ) is UB || prefix(
                    ev,
                    cres_events(run_cfg(lfs, bs, e, st, g2, w)),
                )) by {
                    lemma_run_cfg_events(lfs, bs, e, st, g2, w);
                }
                return (0, st, ht, false);
            }
            // { the callee starts in states that agree }; then its body,
            // with a unit of fuel less
            let f1 = (f - 1) as nat;
            let (body, g1) = (fun.body, ft.ptrs@);
            let end = nblocks(body) as Label;
            lemma_args_has(a, ft.params@, cert, lits, g, ht, env, mode);
            lemma_entry_agree(
                fun, ft, lf, vs, cert, lits, g, ht, env, st1, base, w,
            );
            let (env0, st0) = (entry(fun, vs, env), lentry(lf, vs, st1));
            let (kb, sb, htb, oom) = lemma_cfg(
                body,
                lfs,
                lf.blocks@,
                0,
                end,
                Seq::empty(),
                lf.base,
                mode,
                cert,
                lits,
                g1,
                ht,
                env0,
                st0,
                f1,
                fs,
            );
            let ob = exec(body, env0, f1, mode, fs);
            // { the call has the events of the body }
            if let Some(env1) = end_env(ob) {
                lemma_returned_events(fun, env, d, env1, mode);
            }
            assert(events_of(o) == events_of(ob));
            if oom {
                let ev = events_of(ob);
                lemma_call_ooms(
                    lfs, bs, e, st, st1, ld, lf, vs, next, kb, ev, w,
                );
                return (kb + 1, sb, htb, true);
            }
            match ob {
                Outcome::Done(env1) => {
                    let st2 = lemma_call_done(
                        d,
                        fun,
                        ft,
                        lf,
                        vs,
                        lfs,
                        bs,
                        e,
                        next,
                        base,
                        mode,
                        cert,
                        lits,
                        g,
                        ht,
                        env,
                        st,
                        st1,
                        env1,
                        kb,
                        sb,
                        htb,
                    );
                    (kb + 1, st2, htb, false)
                },
                Outcome::Fault(x, wd) => {
                    let r = CRes::Fault(x, wd);
                    lemma_call_ends(
                        lfs, bs, e, st, st1, ld, lf, vs, next, kb, r, w,
                    );
                    (kb + 1, st, ht, false)
                },
                Outcome::Exit(x, wd) => {
                    let r = CRes::Exit(x, wd);
                    lemma_call_ends(
                        lfs, bs, e, st, st1, ld, lf, vs, next, kb, r, w,
                    );
                    (kb + 1, st, ht, false)
                },
                Outcome::Timeout(wd) => {
                    // { the caller's events at the call lead to the body's }
                    lemma_events_grow(body, env0, f1, mode, fs);
                    lemma_entry_world(fun, vs, env);
                    let ev = wd.events;
                    lemma_call_times_out(
                        lfs,
                        bs,
                        e,
                        st,
                        st1,
                        ld,
                        lf,
                        vs,
                        next,
                        f1,
                        kb,
                        ev,
                        w,
                    );
                    (kb + 1, st, ht, false)
                },
                Outcome::Break(_, _) => {
                    // no `break` leaves the body (its `brk` is empty)
                    (0, st, ht, false)
                },
            }
        },
        _ => (0, st, ht, false),
    }
}

// ===== the compiler =====================================================

pub fn nblocks_of(s: &Stm) -> (r: Option<u32>)
    ensures
        r matches Some(n) ==> n as nat == nblocks(*s),
    decreases *s,
{
    if is_straight(s) {
        return Some(1);
    }
    match s {
        Stm::Seq(a, b) => {
            let (x, y) = (nblocks_of(a)?, nblocks_of(b)?);
            if x > u32::MAX - y {
                return None;
            }
            Some(x + y)
        },
        Stm::If(_, a, b) => {
            let (x, y) = (nblocks_of(a)?, nblocks_of(b)?);
            if x >= u32::MAX - y {
                return None;
            }
            Some(1 + x + y)
        },
        Stm::While(_, b) => {
            let x = nblocks_of(b)?;
            if x == u32::MAX {
                return None;
            }
            Some(1 + x)
        },
        _ => Some(1),
    }
}

/// `next`, then `brk`.
fn push_front(next: Label, brk: &[Label]) -> (r: Vec<Label>)
    ensures
        r@ == seq![next] + brk@,
{
    let mut r = Vec::new();
    r.push(next);
    let mut i: usize = 0;
    while i < brk.len()
        invariant
            i <= brk@.len(),
            r@ == seq![next] + brk@.subrange(0, i as int),
        decreases brk@.len() - i,
    {
        r.push(brk[i]);
        i += 1;
        proof {
            assert(r@ =~= seq![next] + brk@.subrange(0, i as int));
        }
    }
    proof {
        assert(brk@.subrange(0, brk@.len() as int) =~= brk@);
    }
    r
}

/// `bs1` is `bs0` with code for `s` appended, from block `bs0.len()` on,
/// if `ok`; the blocks of `bs0` stay either way.
pub open spec fn appended(
    s: Stm,
    bs0: Seq<BasicBlock>,
    bs1: Seq<BasicBlock>,
    ok: bool,
    next: Label,
    brk: Seq<Label>,
    base: Reg,
    mode: Mode,
) -> bool {
    &&& bs1.len() >= bs0.len()
    &&& forall|l: int| 0 <= l < bs0.len() ==> bs1[l] == bs0[l]
    &&& ok ==> {
        &&& bs1.len() == bs0.len() + nblocks(s)
        &&& bs0.len() <= u32::MAX
        &&& stm_cfg_ok(s, bs1, bs0.len() as Label, next, brk, base, mode)
    }
}

/// Compile `s` into blocks appended to `bs`, with temporaries below
/// `base`; `false` if a label or a register runs out, or `s` does not
/// compile to a control-flow graph.
pub fn compile_cfg(
    s: &Stm,
    next: Label,
    brk: &Vec<Label>,
    base: Reg,
    mode: Mode,
    bs: &mut Vec<BasicBlock>,
) -> (ok: bool)
    requires
        stm_below(*s, base),
    ensures
        appended(*s, old(bs)@, final(bs)@, ok, next, brk@, base, mode),
    decreases *s, 1nat,
{
    if bs.len() >= u32::MAX as usize {
        return false;
    }
    if is_straight(s) {
        return compile_straight(s, next, base, mode, bs);
    }
    match s {
        Stm::Seq(_, _) => compile_seq(s, next, brk, base, mode, bs),
        Stm::If(_, _, _) => compile_if(s, next, brk, base, mode, bs),
        Stm::While(_, _) => compile_while(s, next, brk, base, mode, bs),
        Stm::Break(_) => compile_break(s, brk, base, mode, bs),
        Stm::Call(_, _, _) => compile_call(s, next, base, mode, bs),
        _ => false,
    }
}

/// Straight-line code: one block, then a jump to `next`.
fn compile_straight(
    s: &Stm,
    next: Label,
    base: Reg,
    mode: Mode,
    bs: &mut Vec<BasicBlock>,
) -> (ok: bool)
    requires
        straight(*s),
        stm_below(*s, base),
        old(bs)@.len() < u32::MAX,
    ensures
        forall|brk: Seq<Label>|
            appended(*s, old(bs)@, final(bs)@, ok, next, brk, base, mode),
{
    let is = match compile_stm(s, base, mode) {
        Some(is) => is,
        None => return false,
    };
    bs.push(BasicBlock { instrs: is, term: Term::Br(next) });
    true
}

/// `a; b`: the code for `a`, which goes on to the code for `b`.
fn compile_seq(
    s: &Stm,
    next: Label,
    brk: &Vec<Label>,
    base: Reg,
    mode: Mode,
    bs: &mut Vec<BasicBlock>,
) -> (ok: bool)
    requires
        s is Seq,
        !straight(*s),
        stm_below(*s, base),
        old(bs)@.len() < u32::MAX,
    ensures
        appended(*s, old(bs)@, final(bs)@, ok, next, brk@, base, mode),
    decreases *s, 0nat,
{
    let (a, b) = match s {
        Stm::Seq(a, b) => (a, b),
        _ => return false,
    };
    let e = bs.len() as Label;
    let na = match nblocks_of(a) {
        Some(n) => n,
        None => return false,
    };
    if na > u32::MAX - e {
        return false;
    }
    let m = e + na;
    if !compile_cfg(a, m, brk, base, mode, bs) {
        return false;
    }
    let ghost bs1 = bs@;
    if !compile_cfg(b, next, brk, base, mode, bs) {
        return false;
    }
    proof {
        lemma_cfg_ok_extend(**a, bs1, bs@, e, m, brk@, base, mode);
    }
    true
}

/// `if c then a else b`: a block that computes `c` and branches to the
/// code for `a` or for `b`, which follow it.
fn compile_if(
    s: &Stm,
    next: Label,
    brk: &Vec<Label>,
    base: Reg,
    mode: Mode,
    bs: &mut Vec<BasicBlock>,
) -> (ok: bool)
    requires
        s is If,
        stm_below(*s, base),
        old(bs)@.len() < u32::MAX,
    ensures
        appended(*s, old(bs)@, final(bs)@, ok, next, brk@, base, mode),
    decreases *s, 0nat,
{
    let (c, a, b) = match s {
        Stm::If(c, a, b) => (c, a, b),
        _ => return false,
    };
    let e = bs.len() as Label;
    let ce = match compile_exp(c, base, base, mode) {
        Some(ce) => ce,
        None => return false,
    };
    let na = match nblocks_of(a) {
        Some(n) => n,
        None => return false,
    };
    if na >= u32::MAX - e {
        return false;
    }
    let (la, lb) = (e + 1, e + 1 + na);
    let ghost (ic, o) = (ce.instrs@, ce.opd);
    let term = Term::CondBr(ce.opd, la, lb);
    bs.push(BasicBlock { instrs: ce.instrs, term });
    let ghost bs1 = bs@;
    if !compile_cfg(a, next, brk, base, mode, bs) {
        return false;
    }
    let ghost bs2 = bs@;
    if !compile_cfg(b, next, brk, base, mode, bs) {
        return false;
    }
    proof {
        assert(bs@[e as int] == bs1[e as int]);
        assert(cond_ok(*c, ic, o, base, mode));
        lemma_cfg_ok_extend(**a, bs2, bs@, la, next, brk@, base, mode);
    }
    true
}

/// `while c do b`: a block that computes `c` and branches to the code for
/// `b`, which follows it and jumps back, or to `next`.  In `b`, `Break(0)`
/// jumps to `next`.
fn compile_while(
    s: &Stm,
    next: Label,
    brk: &[Label],
    base: Reg,
    mode: Mode,
    bs: &mut Vec<BasicBlock>,
) -> (ok: bool)
    requires
        s is While,
        stm_below(*s, base),
        old(bs)@.len() < u32::MAX,
    ensures
        appended(*s, old(bs)@, final(bs)@, ok, next, brk@, base, mode),
    decreases *s, 0nat,
{
    let (c, b) = match s {
        Stm::While(c, b) => (c, b),
        _ => return false,
    };
    let e = bs.len() as Label;
    let ce = match compile_exp(c, base, base, mode) {
        Some(ce) => ce,
        None => return false,
    };
    let ghost (ic, o) = (ce.instrs@, ce.opd);
    let term = Term::CondBr(ce.opd, e + 1, next);
    bs.push(BasicBlock { instrs: ce.instrs, term });
    let ghost bs1 = bs@;
    let brk2 = push_front(next, brk);
    if !compile_cfg(b, e, &brk2, base, mode, bs) {
        return false;
    }
    proof {
        assert(bs@[e as int] == bs1[e as int]);
        assert(cond_ok(*c, ic, o, base, mode));
    }
    true
}

/// `Break(n)`: an empty block that jumps to `brk[n]`.
#[allow(unused_variables)] // `base` and `mode` appear only in the contract
fn compile_break(
    s: &Stm,
    brk: &[Label],
    base: Reg,
    mode: Mode,
    bs: &mut Vec<BasicBlock>,
) -> (ok: bool)
    requires
        s is Break,
        old(bs)@.len() < u32::MAX,
    ensures
        forall|next: Label|
            appended(*s, old(bs)@, final(bs)@, ok, next, brk@, base, mode),
{
    let n = match s {
        Stm::Break(n) => *n,
        _ => return false,
    };
    if n as usize >= brk.len() {
        return false;
    }
    let term = Term::Br(brk[n as usize]);
    bs.push(BasicBlock { instrs: Vec::new(), term });
    true
}

/// The control-flow graph of a statement: blocks `0` to `end - 1` hold its
/// code, which starts at block `0`, and block `end` returns.  Its
/// temporaries are the registers below `base`.
fn compile_call(
    s: &Stm,
    next: Label,
    base: Reg,
    mode: Mode,
    bs: &mut Vec<BasicBlock>,
) -> (ok: bool)
    requires
        s is Call,
        stm_below(*s, base),
        old(bs)@.len() < u32::MAX,
    ensures
        forall|brk: Seq<Label>|
            appended(*s, old(bs)@, final(bs)@, ok, next, brk, base, mode),
{
    let (d, k, a) = match s {
        Stm::Call(d, k, a) => (*d, *k, a),
        _ => return false,
    };
    let ca = match compile_args(a, base, base, mode) {
        Some(ca) => ca,
        None => return false,
    };
    let term = Term::Call(ldst_of_exec(d), k, ca.opds, next);
    bs.push(BasicBlock { instrs: ca.instrs, term });
    true
}

pub struct Cfg {
    pub blocks: Vec<BasicBlock>,
    pub base: Reg,
}

pub open spec fn cfg_ok(s: Stm, c: Cfg, mode: Mode) -> bool {
    let end = nblocks(s);
    let bs = c.blocks@;
    &&& bs.len() == end + 1
    &&& end <= u32::MAX
    &&& stm_cfg_ok(s, bs, 0, end as Label, Seq::empty(), c.base, mode)
    &&& bs[end as int].instrs@.len() == 0
    &&& bs[end as int].term == Term::Ret
}

/// Compile a statement to a control-flow graph; `None` if a `break` has
/// no loop to leave, a record does not go to a pointer temporary, or
/// labels or registers run out.
pub fn compile_body(s: &Stm, mode: Mode) -> (r: Option<Cfg>)
    ensures
        r matches Some(c) ==> cfg_ok(*s, c, mode),
{
    let base = stm_bound(s)?;
    let end = nblocks_of(s)?;
    let mut bs: Vec<BasicBlock> = Vec::new();
    let brk: Vec<Label> = Vec::new();
    proof {
        assert(brk@ =~= Seq::<Label>::empty());
    }
    if !compile_cfg(s, end, &brk, base, mode, &mut bs) {
        return None;
    }
    let ghost bs1 = bs@;
    bs.push(BasicBlock { instrs: Vec::new(), term: Term::Ret });
    proof {
        lemma_cfg_ok_extend(*s, bs1, bs@, 0, end, Seq::empty(), base, mode);
    }
    Some(Cfg { blocks: bs, base })
}

/// Compile the result `x` of a function, whose temporaries are below
/// `base`, into an operand.
#[allow(unused_variables)] // `n1` appears only in the proof
fn compile_result(x: &Arg, base: Reg, mode: Mode) -> (r: Option<
    (Vec<Instr>, LArg),
>)
    requires
        arg_below(*x, base),
    ensures
        r matches Some((is, o)) ==> result_ok(*x, is@, o, base, mode),
{
    let (is, o, n1) = match x {
        Arg::Int(e) => {
            let ce = compile_exp(e, base, base, mode)?;
            (ce.instrs, LArg::Int(ce.opd), ce.next)
        },
        Arg::Ptr(p) => {
            let cp = compile_pexp(p, base, base, mode)?;
            (cp.instrs, LArg::Ptr(cp.opd), cp.next)
        },
    };
    proof {
        let none = Seq::<Instr>::empty();
        assert(arg_code_ok(*x, is@, o, base, base, n1, mode));
        lemma_nil_args_code(base, n1, mode);
        let (ix, os) = (is@, Seq::<LArg>::empty());
        let nil = Args::Nil;
        lemma_cons_args_code(
            *x, nil, ix, none, o, os, base, base, n1, n1, mode,
        );
        assert(is@ + none =~= is@);
        assert(seq![o] + os =~= seq![o]);
    }
    Some((is, o))
}

/// Compile function `fun` to a graph: the code for its body, then a block
/// that computes its result and returns.  `None` as for `compile_body`.
pub fn compile_fun(fun: &Fun, mode: Mode) -> (r: Option<LFun>)
    ensures
        r matches Some(lf) ==> fun_cfg_ok(*fun, lf, mode),
{
    // the temporaries: of the body, the result and the parameters
    let (b1, b2) = (stm_bound(&fun.body)?, arg_bound(&fun.result)?);
    let b3 = params_bound(&fun.params)?;
    let base = max_reg(max_reg(b1, b2), b3);
    proof {
        lemma_stm_below_mono(fun.body, b1, base);
        lemma_arg_below_mono(fun.result, b2, base);
        assert forall|i: int| 0 <= i < fun.params@.len() implies
            #[trigger] dst_below(Some(fun.params@[i]), base) by {
            assert(dst_below(Some(fun.params@[i]), b3));
        }
    }
    let end = nblocks_of(&fun.body)?;
    let mut bs: Vec<BasicBlock> = Vec::new();
    let brk: Vec<Label> = Vec::new();
    proof {
        assert(brk@ =~= Seq::<Label>::empty());
    }
    if !compile_cfg(&fun.body, end, &brk, base, mode, &mut bs) {
        return None;
    }
    let (is, o) = compile_result(&fun.result, base, mode)?;
    let ghost bs1 = bs@;
    bs.push(BasicBlock { instrs: is, term: Term::Ret });
    proof {
        let none = Seq::empty();
        lemma_cfg_ok_extend(fun.body, bs1, bs@, 0, end, none, base, mode);
    }
    let params = lparams_of(&fun.params);
    Some(LFun { blocks: bs, params, result: o, base })
}

/// Compile the functions `fs`, in order; `None` if one does not compile.
pub fn compile_funs(fs: &[Fun], mode: Mode) -> (r: Option<Vec<LFun>>)
    ensures
        r matches Some(lfs) ==> funs_cfg_ok(fs@, lfs@, mode),
{
    let mut lfs: Vec<LFun> = Vec::new();
    let mut i: usize = 0;
    while i < fs.len()
        invariant
            i <= fs.len(),
            lfs@.len() == i,
            forall|j: int|
                0 <= j < i ==> #[trigger] fun_cfg_ok(fs@[j], lfs@[j], mode),
        decreases fs.len() - i,
    {
        let lf = compile_fun(&fs[i], mode)?;
        lfs.push(lf);
        i += 1;
    }
    Some(lfs)
}

/// From block `e` in state `st`, given fuel `k` or more, the code runs out
/// of memory or gets past the events `evs`.
pub open spec fn gets_past(
    lfs: Seq<LFun>,
    bs: Seq<BasicBlock>,
    e: Label,
    st: LState,
    k: nat,
    evs: Seq<Event>,
    w: Width,
) -> bool {
    forall|g: nat|
        g >= k ==> (#[trigger] run_cfg(lfs, bs, e, st, g, w) is OutOfMemory
            || prefix(evs, cres_events(run_cfg(lfs, bs, e, st, g, w))))
}

/// The graph of a well-typed statement, started in a state that agrees
/// with the IR's, never has undefined behaviour, whatever the fuel: with
/// `fuel + k` it has ended (or run out of memory) as `lemma_cfg` says, and
/// with `fuel` it has ended the same way or run out of fuel.
proof fn lemma_cfg_defined(
    s: Stm,
    c: Cfg,
    lfs: Seq<LFun>,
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
        cfg_ok(s, c, mode),
        stm_ok(s, cert, lits, g),
        agree(cert, lits, g, ht, env, st, c.base, mode.width),
        funs_have(fs, cert, lits),
        funs_cfg_ok(fs, lfs, mode),
    ensures
        run_cfg(lfs, c.blocks@, 0, st, fuel, mode.width) != CRes::UB,
{
    let (w, bs, base) = (mode.width, c.blocks@, c.base);
    let end = nblocks(s) as Label;
    let none = Seq::empty();
    let (k, st2, ht2, oom) = lemma_cfg(
        s,
        lfs,
        bs,
        0,
        end,
        none,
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
    );
    let r = run_cfg(lfs, bs, 0, st, fuel, w);
    if oom {
        let ev = events_of(exec(s, env, fuel, mode, fs));
        assert(cres_oom(run_cfg(lfs, bs, 0, st, fuel + k, w), ev));
    } else if let Outcome::Done(env2) = exec(s, env, fuel, mode, fs) {
        assert(run(bs[end as int].instrs@, st2, w) == LRes::Ok(st2));
        assert(run_cfg(lfs, bs, 0, st, fuel + k, w)
            == run_cfg(lfs, bs, end, st2, fuel, w));
    }
    if !(r is Timeout) {
        lemma_run_cfg_mono(lfs, bs, 0, st, fuel, fuel + k, w);
    }
}

/// **Correctness of the control-flow graph.**  Let the statement be
/// well-typed under certificate `cert`, and let the graph start in a
/// machine state that agrees with the IR's under heap typing `ht`.  Then
/// the graph never has undefined behaviour.  When it ends with fuel
/// `fuel`, the IR ends the same way with that fuel: it returns in a state
/// that agrees with the IR's end state, for a heap typing that extends
/// `ht`, or faults or exits as the IR does, in the same world.  When the
/// IR ends, the graph ends the same way with enough fuel, and when the IR
/// runs out of fuel, so does the graph.  Either may instead stop because
/// the runtime has no room for an object; its events are then a prefix of
/// the IR's.
///
/// The events of a run that does not end correspond as prefixes
/// (decision 41): with the same fuel, the graph's events are a prefix of
/// the IR's however it stops, and when the IR runs out of fuel, the graph
/// gets past the IR's events with enough fuel, or runs out of memory.
pub proof fn theorem_cfg_correct(
    s: Stm,
    c: Cfg,
    lfs: Seq<LFun>,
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
        cfg_ok(s, c, mode),
        stm_ok(s, cert, lits, g),
        agree(cert, lits, g, ht, env, st, c.base, mode.width),
        funs_have(fs, cert, lits),
        funs_cfg_ok(fs, lfs, mode),
    ensures
        ({
            let (bs, w, base) = (c.blocks@, mode.width, c.base);
            let ir = exec(s, env, fuel, mode, fs);
            let ll = run_cfg(lfs, bs, 0, st, fuel, w);
            &&& ll != CRes::UB
            // what the graph does with this fuel, the IR does with it
            &&& ll matches CRes::Ret(st2, _) ==> ir matches Outcome::Done(env2)
                && agree_grown(cert, lits, g, ht, env2, st2, base, w)
            &&& ll matches CRes::Fault(x, wd) ==> ir == Outcome::Fault(x, wd)
            &&& ll matches CRes::Exit(x, wd) ==> ir == Outcome::Exit(x, wd)
            &&& ll matches CRes::OutOfMemory(wd) ==> prefix(
                wd.events,
                events_of(ir),
            )
            &&& ll matches CRes::Timeout(wd) ==> prefix(
                wd.events,
                events_of(ir),
            )
            // what the IR does, the graph does with enough fuel, unless it
            // runs out of memory
            &&& ir matches Outcome::Done(env2) ==> exists|f2: nat|
                #[trigger] run_cfg(lfs, bs, 0, st, f2, w) is OutOfMemory || (
                run_cfg(lfs, bs, 0, st, f2, w) matches CRes::Ret(st2, _)
                    && agree_grown(cert, lits, g, ht, env2, st2, base, w))
            &&& ir matches Outcome::Fault(x, wd) ==> exists|f2: nat|
                #[trigger] run_cfg(lfs, bs, 0, st, f2, w) is OutOfMemory
                    || run_cfg(lfs, bs, 0, st, f2, w) == CRes::Fault(x, wd)
            &&& ir matches Outcome::Exit(x, wd) ==> exists|f2: nat|
                #[trigger] run_cfg(lfs, bs, 0, st, f2, w) is OutOfMemory
                    || run_cfg(lfs, bs, 0, st, f2, w) == CRes::Exit(x, wd)
            &&& ir is Timeout ==> ll is Timeout || ll is OutOfMemory
            &&& ir matches Outcome::Timeout(wd) ==> exists|k: nat|
                #[trigger] gets_past(lfs, bs, 0, st, k, wd.events, w)
        }),
{
    let w = mode.width;
    let bs = c.blocks@;
    let end = nblocks(s) as Label;
    let none = Seq::empty();
    let base = c.base;
    let (k, st2, ht2, oom) = lemma_cfg(
        s,
        lfs,
        bs,
        0,
        end,
        none,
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
    );
    let r = run_cfg(lfs, bs, 0, st, fuel, w);
    let ir = exec(s, env, fuel, mode, fs);
    lemma_cfg_defined(s, c, lfs, mode, cert, lits, g, ht, env, st, fuel, fs);
    if oom {
        // out of memory given fuel k or more, and so with this fuel unless
        // it runs out of fuel first, with a prefix of what it has then
        let ev = events_of(ir);
        assert(cres_oom(run_cfg(lfs, bs, 0, st, fuel + k, w), ev));
        assert(cres_oom(run_cfg(lfs, bs, 0, st, k, w), ev));
        if !(r is Timeout) {
            lemma_run_cfg_mono(lfs, bs, 0, st, fuel, fuel + k, w);
        } else {
            lemma_run_cfg_events_mono(lfs, bs, 0, st, fuel, fuel + k, w);
            let wo = run_cfg(lfs, bs, 0, st, fuel + k, w)->OutOfMemory_0;
            lemma_prefix_trans(r->Timeout_0.events, wo.events, ev);
        }
        if ir is Timeout {
            assert(gets_past(lfs, bs, 0, st, k, ev, w));
        }
        return ;
    }
    match ir {
        Outcome::Done(env2) => {
            // { at `end` after k jumps, in st2 }: it returns
            assert(agree(cert, lits, g, ht2, env2, st2, base, w));
            assert(run(bs[end as int].instrs@, st2, w) == LRes::Ok(st2));
            assert(run_cfg(lfs, bs, end, st2, fuel, w) == CRes::Ret(st2, fuel));
            assert(run_cfg(lfs, bs, 0, st, fuel + k, w)
                == run_cfg(lfs, bs, end, st2, fuel, w));
            assert(run_cfg(lfs, bs, 0, st, k, w)
                == run_cfg(lfs, bs, end, st2, 0, w));
            if !(r is Timeout) {
                lemma_run_cfg_mono(lfs, bs, 0, st, fuel, fuel + k, w);
            } else {
                // { out of fuel on the way, with a prefix of env2's events }
                lemma_run_cfg_events_mono(lfs, bs, 0, st, fuel, fuel + k, w);
            }
        },
        Outcome::Fault(x, wd) => {
            let e = CRes::Fault(x, wd);
            assert(run_cfg(lfs, bs, 0, st, fuel + k, w) == e);
            assert(run_cfg(lfs, bs, 0, st, k, w) == e);
            if !(r is Timeout) {
                lemma_run_cfg_mono(lfs, bs, 0, st, fuel, fuel + k, w);
            } else {
                lemma_run_cfg_events_mono(lfs, bs, 0, st, fuel, fuel + k, w);
            }
        },
        Outcome::Exit(x, wd) => {
            let e = CRes::Exit(x, wd);
            assert(run_cfg(lfs, bs, 0, st, fuel + k, w) == e);
            assert(run_cfg(lfs, bs, 0, st, k, w) == e);
            if !(r is Timeout) {
                lemma_run_cfg_mono(lfs, bs, 0, st, fuel, fuel + k, w);
            } else {
                lemma_run_cfg_events_mono(lfs, bs, 0, st, fuel, fuel + k, w);
            }
        },
        Outcome::Timeout(wd) => {
            // out of fuel with a prefix of the IR's events; and with fuel k
            // or more it gets past them, as it is never undefined
            assert(ctimeout_within(r, wd.events));
            assert forall|f2: nat| f2 >= k implies (#[trigger] run_cfg(
                lfs,
                bs,
                0,
                st,
                f2,
                w,
            ) is OutOfMemory || prefix(
                wd.events,
                cres_events(run_cfg(lfs, bs, 0, st, f2, w)),
            )) by {
                lemma_cfg_defined(
                    s, c, lfs, mode, cert, lits, g, ht, env, st, f2, fs,
                );
            }
            assert(gets_past(lfs, bs, 0, st, k, wd.events, w));
        },
        _ => {
            // no `break` leaves the statement (`brk` is empty)
        },
    }
}

} // verus!
