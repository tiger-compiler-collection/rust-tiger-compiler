//! Verified compilation of whole programs, and the compiler from the IR on:
//! the optimiser, then code generation.
//!
//! `theorem_prog_correct` covers `compile_prog`, and `theorem_compile_correct`
//! covers `compile`.  The entry of the runtime calls the main graph, then
//! flushes the output and exits (`RUNTIME_SPEC.md` §4).  This part is outside
//! the theorems.

use crate::cfg::*;
use crate::ir::*;
#[allow(unused_imports)] // used only in specifications and proofs
use crate::layout::*;
use crate::lir::*;
use crate::pipeline::*;
use crate::prog::*;
use crate::sem::*;
#[allow(unused_imports)] // used only in specifications and proofs
use crate::shape::*;
#[allow(unused_imports)] // used only in specifications and proofs
use crate::shape_sound::*;
use alloc::vec::Vec;
use vstd::prelude::*;

verus! {

// ===== compiled programs ================================================

/// A compiled program: the string literals, a graph for each function, and
/// the graph of the main statement.
pub struct LProg {
    pub strs: Vec<Vec<u8>>,
    pub funs: Vec<LFun>,
    pub main: Cfg,
}

/// `lp` is code for `p`: the same string literals, the functions' graphs
/// (`funs_cfg_ok`) and the main statement's (`cfg_ok`).
pub open spec fn prog_cfg_ok(p: Prog, lp: LProg, mode: Mode) -> bool {
    &&& lp.strs == p.strs
    &&& funs_cfg_ok(p.funs@, lp.funs@, mode)
    &&& cfg_ok(p.main, lp.main, mode)
}

/// A run of `p` in the IR on the input `input`, with fuel `fuel`.
pub open spec fn exec_prog(
    p: Prog,
    input: Seq<u8>,
    fuel: nat,
    mode: Mode,
) -> Outcome {
    exec(p.main, init_env(p, input), fuel, mode, p.funs@)
}

/// A run of the compiled program on the input `input`, with a cap of `cap`
/// bytes for the runtime and fuel `fuel`.
pub open spec fn run_prog(
    lp: LProg,
    input: Seq<u8>,
    cap: nat,
    fuel: nat,
    w: Width,
) -> CRes {
    let st = init_state(lp.strs@, input, cap);
    run_cfg(lp.funs@, lp.main.blocks@, 0, st, fuel, w)
}

/// The machine's state `st` agrees with the IR's state `env` at the end of
/// a run of `p`, for a heap typing that extends the one it starts with.
pub open spec fn end_agrees(
    p: Prog,
    lp: LProg,
    cert: Cert,
    env: Env,
    st: LState,
    w: Width,
) -> bool {
    let n = p.strs@.len();
    agree_grown(cert, n, cert.main@, init_tys(n), env, st, lp.main.base, w)
}

/// Given fuel `k` or more, the compiled program runs out of memory or gets
/// past the events `evs`.
pub open spec fn prog_gets_past(
    lp: LProg,
    input: Seq<u8>,
    cap: nat,
    k: nat,
    evs: Seq<Event>,
    w: Width,
) -> bool {
    let st = init_state(lp.strs@, input, cap);
    gets_past(lp.funs@, lp.main.blocks@, 0, st, k, evs, w)
}

/// Compile a program; `None` if a function or the main statement does not
/// compile (see `compile_body`).
pub fn compile_prog(p: Prog, mode: Mode) -> (r: Option<LProg>)
    ensures
        r matches Some(lp) ==> prog_cfg_ok(p, lp, mode),
{
    let Prog { strs: lits, funs: fs, main: body } = p;
    let lfuns = compile_funs(&fs, mode)?;
    let lmain = compile_body(&body, mode)?;
    Some(LProg { strs: lits, funs: lfuns, main: lmain })
}

/// **Correctness of a compiled program.**  Let `p` be well-typed under
/// the certificate `cert`, and `lp` code for it, run with a cap below
/// `2^(W-1)` bytes.  Then, as `theorem_cfg_correct` says of a statement:
/// the compiled program never has undefined behaviour; when it ends with
/// some fuel, the IR ends the same way with that fuel (returning in an
/// agreeing state, or faulting or exiting in the same world); when the IR
/// ends, it ends the same way with enough fuel; when the IR runs out of
/// fuel, so does it, and it gets past the IR's events with enough fuel.
/// Or it runs out of memory, with a prefix of the IR's events.  The main
/// statement never ends by a `break`.
pub proof fn theorem_prog_correct(
    p: Prog,
    lp: LProg,
    cert: Cert,
    input: Seq<u8>,
    cap: nat,
    fuel: nat,
    mode: Mode,
)
    requires
        prog_cfg_ok(p, lp, mode),
        shapes_ok(p, cert),
        cap <= max_int(mode.width),
    ensures
        ({
            let w = mode.width;
            let ir = exec_prog(p, input, fuel, mode);
            let ll = run_prog(lp, input, cap, fuel, w);
            &&& ll != CRes::UB
            &&& !(ir is Break)
            // what the machine does with this fuel, the IR does with it
            &&& ll matches CRes::Ret(st2, _) ==> ir matches Outcome::Done(env2)
                && end_agrees(p, lp, cert, env2, st2, w)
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
            // what the IR does, the machine does with enough fuel, unless
            // it runs out of memory
            &&& ir matches Outcome::Done(env2) ==> exists|g: nat|
                #[trigger] run_prog(lp, input, cap, g, w) is OutOfMemory || (
                run_prog(lp, input, cap, g, w) matches CRes::Ret(st2, _)
                    && end_agrees(p, lp, cert, env2, st2, w))
            &&& ir matches Outcome::Fault(x, wd) ==> exists|g: nat|
                #[trigger] run_prog(lp, input, cap, g, w) is OutOfMemory
                    || run_prog(lp, input, cap, g, w) == CRes::Fault(x, wd)
            &&& ir matches Outcome::Exit(x, wd) ==> exists|g: nat|
                #[trigger] run_prog(lp, input, cap, g, w) is OutOfMemory
                    || run_prog(lp, input, cap, g, w) == CRes::Exit(x, wd)
            &&& ir is Timeout ==> ll is Timeout || ll is OutOfMemory
            &&& ir matches Outcome::Timeout(wd) ==> exists|k: nat|
                #[trigger] prog_gets_past(lp, input, cap, k, wd.events, w)
        }),
{
    let w = mode.width;
    let n = p.strs@.len();
    let (env, st) = (init_env(p, input), init_state(p.strs@, input, cap));
    let (c, lfs, bs, fs) = (lp.main, lp.funs@, lp.main.blocks@, p.funs@);
    let (g, ht) = (cert.main@, init_tys(n));
    // { the start states agree, and the functions are well-typed }
    lemma_init_agree(p, cert, input, cap, c.base, w);
    assert(funs_have(fs, cert, n));
    theorem_cfg_correct(
        p.main, c, lfs, mode, cert, n, g, ht, env, st, fuel, fs,
    );
    let end = nblocks(p.main) as Label;
    let none = Seq::empty();
    lemma_cfg_breaks(p.main, bs, 0, end, none, c.base, mode, env, fuel, fs);
    // the witnesses, as runs of the program
    match exec(p.main, env, fuel, mode, fs) {
        Outcome::Done(env2) => {
            let g2 = choose|g2: nat|
                #[trigger] run_cfg(lfs, bs, 0, st, g2, w) is OutOfMemory || (
                run_cfg(lfs, bs, 0, st, g2, w) matches CRes::Ret(st2, _)
                    && agree_grown(cert, n, g, ht, env2, st2, c.base, w));
            assert(run_prog(lp, input, cap, g2, w)
                == run_cfg(lfs, bs, 0, st, g2, w));
        },
        Outcome::Fault(x, wd) => {
            let g2 = choose|g2: nat|
                #[trigger] run_cfg(lfs, bs, 0, st, g2, w) is OutOfMemory
                    || run_cfg(lfs, bs, 0, st, g2, w) == CRes::Fault(x, wd);
            assert(run_prog(lp, input, cap, g2, w)
                == run_cfg(lfs, bs, 0, st, g2, w));
        },
        Outcome::Exit(x, wd) => {
            let g2 = choose|g2: nat|
                #[trigger] run_cfg(lfs, bs, 0, st, g2, w) is OutOfMemory
                    || run_cfg(lfs, bs, 0, st, g2, w) == CRes::Exit(x, wd);
            assert(run_prog(lp, input, cap, g2, w)
                == run_cfg(lfs, bs, 0, st, g2, w));
        },
        Outcome::Timeout(wd) => {
            let k = choose|k: nat|
                #[trigger] gets_past(lfs, bs, 0, st, k, wd.events, w);
            assert(prog_gets_past(lp, input, cap, k, wd.events, w));
        },
        Outcome::Break(_, _) => {},
    }
}

// ===== the pipeline =====================================================

/// `lp` is what `compile` gives for `p`, through the optimised program
/// `q`: `q` is equivalent to `p` and keeps its string literals and its
/// types, and `lp` is code for `q`.
pub open spec fn compiles_to(p: Prog, q: Prog, lp: LProg, mode: Mode) -> bool {
    &&& prog_equiv(p, q, mode)
    &&& q.strs == p.strs
    &&& forall|c: Cert| shapes_ok(p, c) ==> #[trigger] shapes_ok(q, c)
    &&& prog_cfg_ok(q, lp, mode)
}

/// `lp` is what `compile` gives for `p`, through some optimised program.
pub open spec fn compiled_from(p: Prog, lp: LProg, mode: Mode) -> bool {
    exists|q: Prog| #[trigger] compiles_to(p, q, lp, mode)
}

/// The compiler from the IR on: the optimiser with `passes` (none, to keep
/// the program as it is), then code generation.  `None` if the optimised
/// program does not compile (see `compile_prog`).
pub fn compile(passes: &[Pass], p: Prog, mode: Mode) -> (r: Option<
    LProg,
>)
    ensures
        r matches Some(lp) ==> compiled_from(p, lp, mode),
{
    let ghost p0 = p;
    let q = optimize_prog(passes, p, mode);
    let ghost q0 = q;
    let r = compile_prog(q, mode);
    proof {
        if r is Some {
            assert(compiles_to(p0, q0, r->Some_0, mode));
        }
    }
    r
}

/// What the compiled program does with fuel `g`, the source `p` does with
/// some fuel: it returns in an agreeing state, or faults or exits the same
/// way in the same world; or the machine runs out of fuel or memory, with
/// events that are a prefix of the source's with some fuel.  And it never
/// has undefined behaviour.
pub open spec fn machine_in_source(
    p: Prog,
    lp: LProg,
    cert: Cert,
    input: Seq<u8>,
    cap: nat,
    g: nat,
    mode: Mode,
) -> bool {
    let w = mode.width;
    let ll = run_prog(lp, input, cap, g, w);
    &&& ll != CRes::UB
    &&& ll matches CRes::Ret(st2, _) ==> exists|f: nat|
        #[trigger] exec_prog(p, input, f, mode) matches Outcome::Done(env2)
            && end_agrees(p, lp, cert, env2, st2, w)
    &&& ll matches CRes::Fault(x, wd) ==> exists|f: nat|
        #[trigger] exec_prog(p, input, f, mode) == Outcome::Fault(x, wd)
    &&& ll matches CRes::Exit(x, wd) ==> exists|f: nat|
        #[trigger] exec_prog(p, input, f, mode) == Outcome::Exit(x, wd)
    &&& (ll is Timeout || ll is OutOfMemory) ==> exists|f: nat|
        prefix(
            cres_events(ll),
            events_of(#[trigger] exec_prog(p, input, f, mode)),
        )
}

/// What the source `p` does with fuel `f`, the compiled program does with
/// some fuel, unless it runs out of memory: it returns in an agreeing
/// state, or faults or exits the same way in the same world; and when the
/// source runs out of fuel, the machine gets past its events with enough
/// fuel.
pub open spec fn source_in_machine(
    p: Prog,
    lp: LProg,
    cert: Cert,
    input: Seq<u8>,
    cap: nat,
    f: nat,
    mode: Mode,
) -> bool {
    let w = mode.width;
    let ir = exec_prog(p, input, f, mode);
    &&& ir matches Outcome::Done(env2) ==> exists|g: nat|
        #[trigger] run_prog(lp, input, cap, g, w) is OutOfMemory || (run_prog(
            lp,
            input,
            cap,
            g,
            w,
        ) matches CRes::Ret(st2, _) && end_agrees(p, lp, cert, env2, st2, w))
    &&& ir matches Outcome::Fault(x, wd) ==> exists|g: nat|
        #[trigger] run_prog(lp, input, cap, g, w) is OutOfMemory
            || run_prog(lp, input, cap, g, w) == CRes::Fault(x, wd)
    &&& ir matches Outcome::Exit(x, wd) ==> exists|g: nat|
        #[trigger] run_prog(lp, input, cap, g, w) is OutOfMemory
            || run_prog(lp, input, cap, g, w) == CRes::Exit(x, wd)
    &&& ir matches Outcome::Timeout(wd) ==> exists|k: nat|
        #[trigger] prog_gets_past(lp, input, cap, k, wd.events, w)
}

/// A run that has ended with fuel `g`, or run out of memory, gets past the
/// events `evs` with fuel `g` or more, if it got past them with `g`: with
/// more fuel it ends the same way.
proof fn lemma_end_gets_past(
    lfs: Seq<LFun>,
    bs: Seq<BasicBlock>,
    e: Label,
    st: LState,
    g: nat,
    evs: Seq<Event>,
    w: Width,
)
    requires
        ({
            let r = run_cfg(lfs, bs, e, st, g, w);
            r is OutOfMemory || (!(r is Timeout) && prefix(evs, cres_events(r)))
        }),
    ensures
        gets_past(lfs, bs, e, st, g, evs, w),
{
    assert forall|g2: nat| g2 >= g implies (#[trigger] run_cfg(
        lfs,
        bs,
        e,
        st,
        g2,
        w,
    ) is OutOfMemory || prefix(
        evs,
        cres_events(run_cfg(lfs, bs, e, st, g2, w)),
    )) by {
        lemma_run_cfg_mono(lfs, bs, e, st, g, g2, w);
    }
}

/// Getting past events `evs2` is getting past every prefix of them.
proof fn lemma_gets_past_prefix(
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
        gets_past(lfs, bs, e, st, k, evs2, w),
        prefix(evs, evs2),
    ensures
        gets_past(lfs, bs, e, st, k, evs, w),
{
    assert forall|g: nat| g >= k implies (#[trigger] run_cfg(
        lfs,
        bs,
        e,
        st,
        g,
        w,
    ) is OutOfMemory || prefix(
        evs,
        cres_events(run_cfg(lfs, bs, e, st, g, w)),
    )) by {
        let r = run_cfg(lfs, bs, e, st, g, w);
        if !(r is OutOfMemory) {
            lemma_prefix_trans(evs, evs2, cres_events(r));
        }
    }
}

/// The run of `q` with fuel `f2` gets past the events `evs`: then the
/// compiled program does, with enough fuel.  If `q` runs out of fuel, the
/// machine gets past its events (`theorem_prog_correct`); if it ends, the
/// machine ends the same way with some fuel, and with more.
proof fn lemma_machine_gets_past(
    q: Prog,
    lp: LProg,
    cert: Cert,
    input: Seq<u8>,
    cap: nat,
    f2: nat,
    evs: Seq<Event>,
    mode: Mode,
)
    requires
        prog_cfg_ok(q, lp, mode),
        shapes_ok(q, cert),
        cap <= max_int(mode.width),
        prefix(evs, events_of(exec_prog(q, input, f2, mode))),
    ensures
        exists|k: nat|
            #[trigger] prog_gets_past(lp, input, cap, k, evs, mode.width),
{
    let w = mode.width;
    let n = q.strs@.len();
    let st = init_state(lp.strs@, input, cap);
    let (lfs, bs) = (lp.funs@, lp.main.blocks@);
    theorem_prog_correct(q, lp, cert, input, cap, f2, mode);
    match exec_prog(q, input, f2, mode) {
        Outcome::Timeout(wq) => {
            let k = choose|k: nat|
                #[trigger] prog_gets_past(lp, input, cap, k, wq.events, w);
            lemma_gets_past_prefix(lfs, bs, 0, st, k, evs, wq.events, w);
            assert(prog_gets_past(lp, input, cap, k, evs, w));
        },
        Outcome::Done(env2) => {
            let g = choose|g: nat|
                #[trigger] run_prog(lp, input, cap, g, w) is OutOfMemory || (
                run_prog(lp, input, cap, g, w) matches CRes::Ret(st2, _)
                    && end_agrees(q, lp, cert, env2, st2, w));
            if let CRes::Ret(st2, _) = run_prog(lp, input, cap, g, w) {
                // { the machine's world is the IR's }
                let ht2 = choose|ht2: HeapTys|
                    grows(init_tys(n), ht2) && #[trigger] agree(
                        cert,
                        n,
                        cert.main@,
                        ht2,
                        env2,
                        st2,
                        lp.main.base,
                        w,
                    );
                assert(st2.world == env2.world);
            }
            lemma_end_gets_past(lfs, bs, 0, st, g, evs, w);
            assert(prog_gets_past(lp, input, cap, g, evs, w));
        },
        Outcome::Fault(x, wd) => {
            let g = choose|g: nat|
                #[trigger] run_prog(lp, input, cap, g, w) is OutOfMemory
                    || run_prog(lp, input, cap, g, w) == CRes::Fault(x, wd);
            lemma_end_gets_past(lfs, bs, 0, st, g, evs, w);
            assert(prog_gets_past(lp, input, cap, g, evs, w));
        },
        Outcome::Exit(x, wd) => {
            let g = choose|g: nat|
                #[trigger] run_prog(lp, input, cap, g, w) is OutOfMemory
                    || run_prog(lp, input, cap, g, w) == CRes::Exit(x, wd);
            lemma_end_gets_past(lfs, bs, 0, st, g, evs, w);
            assert(prog_gets_past(lp, input, cap, g, evs, w));
        },
        Outcome::Break(_, _) => {},
    }
}

/// The machine's run is that of the optimised program `q`
/// (`theorem_prog_correct`), whose run is matched by one of the source
/// (`prog_matches`).
proof fn lemma_machine_in_source(
    p: Prog,
    q: Prog,
    lp: LProg,
    cert: Cert,
    input: Seq<u8>,
    cap: nat,
    g: nat,
    mode: Mode,
)
    requires
        compiles_to(p, q, lp, mode),
        shapes_ok(p, cert),
        cap <= max_int(mode.width),
    ensures
        machine_in_source(p, lp, cert, input, cap, g, mode),
{
    let w = mode.width;
    let env = init_env(p, input);
    assert(init_env(q, input) == env);
    assert(shapes_ok(q, cert));
    theorem_prog_correct(q, lp, cert, input, cap, g, mode);
    // { the source's run with some fuel f gets at least as far as q's }
    use_prog_matches(q, p, mode, env, g);
    let f = prog_match_fuel(q, p, mode, env, g);
    let (oq, op) = (exec_prog(q, input, g, mode), exec_prog(p, input, f, mode));
    let ll = run_prog(lp, input, cap, g, w);
    if ll is Timeout || ll is OutOfMemory {
        if let Outcome::Timeout(wq) = oq {
            lemma_prefix_trans(cres_events(ll), wq.events, events_of(op));
        }
    }
}

/// The source's run is matched by one of the optimised program `q`
/// (`prog_matches`), which the machine follows (`theorem_prog_correct`).
proof fn lemma_source_in_machine(
    p: Prog,
    q: Prog,
    lp: LProg,
    cert: Cert,
    input: Seq<u8>,
    cap: nat,
    f: nat,
    mode: Mode,
)
    requires
        compiles_to(p, q, lp, mode),
        shapes_ok(p, cert),
        cap <= max_int(mode.width),
    ensures
        source_in_machine(p, lp, cert, input, cap, f, mode),
{
    let env = init_env(p, input);
    assert(init_env(q, input) == env);
    assert(shapes_ok(q, cert));
    // { q's run with some fuel f2 gets at least as far as the source's }
    use_prog_matches(p, q, mode, env, f);
    let f2 = prog_match_fuel(p, q, mode, env, f);
    theorem_prog_correct(q, lp, cert, input, cap, f2, mode);
    if let Outcome::Timeout(wd) = exec_prog(p, input, f, mode) {
        lemma_machine_gets_past(q, lp, cert, input, cap, f2, wd.events, mode);
    }
}

/// **Correctness of the compiler from the IR on.**  Let `lp` be what
/// `compile` gives for `p`, with any passes, `p` be well-typed under the
/// certificate `cert`, and the cap be below `2^(W-1)` bytes.  Then what
/// the compiled program does with some fuel, `p` does with some fuel, and
/// the other way round, unless the machine runs out of memory first
/// (`machine_in_source`, `source_in_machine`).
pub proof fn theorem_compile_correct(
    p: Prog,
    lp: LProg,
    cert: Cert,
    input: Seq<u8>,
    cap: nat,
    fuel: nat,
    mode: Mode,
)
    requires
        compiled_from(p, lp, mode),
        shapes_ok(p, cert),
        cap <= max_int(mode.width),
    ensures
        machine_in_source(p, lp, cert, input, cap, fuel, mode),
        source_in_machine(p, lp, cert, input, cap, fuel, mode),
{
    let q = choose|q: Prog| #[trigger] compiles_to(p, q, lp, mode);
    lemma_machine_in_source(p, q, lp, cert, input, cap, fuel, mode);
    lemma_source_in_machine(p, q, lp, cert, input, cap, fuel, mode);
}

/// **The compiled program diverges with the source.**  When `p` runs out
/// of every fuel, the compiled program runs out of every fuel, or of
/// memory.
pub proof fn theorem_compile_diverges(
    p: Prog,
    lp: LProg,
    cert: Cert,
    input: Seq<u8>,
    cap: nat,
    mode: Mode,
)
    requires
        compiled_from(p, lp, mode),
        shapes_ok(p, cert),
        cap <= max_int(mode.width),
        forall|f: nat| #[trigger] exec_prog(p, input, f, mode) is Timeout,
    ensures
        forall|g: nat|
            #[trigger] run_prog(lp, input, cap, g, mode.width) is Timeout
                || run_prog(lp, input, cap, g, mode.width) is OutOfMemory,
{
    let w = mode.width;
    assert forall|g: nat| #[trigger] run_prog(lp, input, cap, g, w) is Timeout
        || run_prog(lp, input, cap, g, w) is OutOfMemory by {
        theorem_compile_correct(p, lp, cert, input, cap, g, mode);
        // { a run that ended would be matched by one of p that ends }
    }
}

} // verus!
