//! The reference semantics of the IR (specification only).
//!
//! The IR has no undefined behaviour.  `exec` runs a statement with fuel, and
//! each loop iteration and each call uses one unit.  The section "The
//! specification" of `README.md` explains the model.

use crate::ir::*;
use vstd::prelude::*;

verus! {

/// Target integer width.
#[derive(Clone, Copy, Debug)]
pub enum Width {
    W32,
    W64,
}

/// What signed overflow (including `MIN / -1`) does.
#[derive(Clone, Copy, Debug)]
pub enum Overflow {
    /// Two's-complement wrap-around.
    Wrap,
    /// A runtime error, like `-fsanitize=signed-integer-overflow` with
    /// `-fno-sanitize-recover`.
    Trap,
}

/// Arithmetic semantics: target width and overflow behaviour.
#[derive(Clone, Copy, Debug)]
pub struct Mode {
    pub width: Width,
    pub overflow: Overflow,
}

/// Runtime errors.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Fault {
    DivByZero,
    Overflow,
    /// A field or element of `nil`.
    Nil,
    /// An array index outside the array.
    Bounds,
    /// `chr(i)` with `i` outside `0..=255`.
    ChrRange,
    /// `substring(s, f, n)` outside `s`.
    SubstringRange,
    /// An array of negative length.
    NegativeSize,
}

/// A block of memory.
pub type Block = nat;

/// A pointer: `nil`, or a block.
pub enum Ptr {
    Null,
    Ref(Block),
}

/// A value of either sort: what a field or an element holds, and what is
/// passed to and returned from a call.
pub enum Val {
    Int(int),
    Ptr(Ptr),
}

/// What a block holds.
pub enum Obj {
    /// Words: the fields of a record, or the elements of an array.  Their
    /// number never changes.
    Words(Seq<Val>),
    /// The characters of a string.  They never change.
    Bytes(Seq<u8>),
}

/// Memory: the blocks allocated so far, and the next block to allocate.
pub struct Mem {
    pub blocks: Map<Block, Obj>,
    pub next: Block,
}

/// A place in memory, found: word `index` of block `block`.
pub struct Loc {
    pub block: Block,
    pub index: nat,
}

/// Result of evaluating an integer expression.
pub enum Ev {
    Val(int),
    Err(Fault),
}

/// Result of evaluating a pointer expression.
pub enum PEv {
    Val(Ptr),
    Err(Fault),
}

/// Result of evaluating an address.
pub enum LEv {
    Loc(Loc),
    Err(Fault),
}

/// Result of evaluating an expression of either sort.
pub enum VEv {
    Val(Val),
    Err(Fault),
}

/// Result of evaluating the arguments of a call.
pub enum Evs {
    Vals(Seq<Val>),
    Err(Fault),
}

/// An observable event.
pub enum Event {
    /// Bytes written to standard output.
    Out(Seq<u8>),
    /// Standard output flushed.
    Flush,
    /// A byte read from standard input, or the end of the input.
    In(Option<u8>),
}

/// The program's dealings with the outside world: the events so far, and
/// the input not yet read.
pub struct World {
    pub events: Seq<Event>,
    pub input: Seq<u8>,
}

/// Machine state: integer and pointer temporaries, memory and the outside
/// world.  An integer temporary that was never set reads as `0`, a pointer
/// temporary as `nil`.  Integers in temporaries are stored as `i64`, and
/// integers are truncated to the target width when read.
pub struct Env {
    pub temps: Map<Temp, i64>,
    pub ptrs: Map<Temp, Ptr>,
    pub mem: Mem,
    pub world: World,
}

/// How a run ends.  Every outcome keeps the outside world, so the events
/// before a fault, an `exit` or the end of the fuel are observable too.
pub enum Outcome {
    Done(Env),
    /// A `break` left the statement in this state, and still has to leave
    /// this many enclosing loops after the innermost one.
    Break(nat, Env),
    Fault(Fault, World),
    /// `exit(code)` ended the program.
    Exit(int, World),
    /// Out of fuel.
    Timeout(World),
}

pub open spec fn events_of(o: Outcome) -> Seq<Event> {
    match o {
        Outcome::Done(env) => env.world.events,
        Outcome::Break(_, env) => env.world.events,
        Outcome::Fault(_, w) => w.events,
        Outcome::Exit(_, w) => w.events,
        Outcome::Timeout(w) => w.events,
    }
}

/// `a` is a prefix of `b`.
pub open spec fn prefix(a: Seq<Event>, b: Seq<Event>) -> bool {
    a.len() <= b.len() && forall|i: int| 0 <= i < a.len() ==> a[i] == b[i]
}

/// `o2` gets at least as far as `o1`: if `o1` ran out of fuel, `o2` has at
/// least its events; otherwise the two are the same.
pub open spec fn approx(o1: Outcome, o2: Outcome) -> bool {
    match o1 {
        Outcome::Timeout(w) => prefix(w.events, events_of(o2)),
        _ => o1 == o2,
    }
}

pub proof fn lemma_prefix_trans(a: Seq<Event>, b: Seq<Event>, c: Seq<Event>)
    requires
        prefix(a, b),
        prefix(b, c),
    ensures
        prefix(a, c),
{
    assert forall|i: int| 0 <= i < a.len() implies a[i] == c[i] by {
        assert(a[i] == b[i]);
    }
}

pub proof fn lemma_prefix_push(a: Seq<Event>, e: Event)
    ensures
        prefix(a, a.push(e)),
{
    assert forall|i: int| 0 <= i < a.len() implies a[i] == a.push(e)[i] by {}
}

pub proof fn lemma_approx_trans(o1: Outcome, o2: Outcome, o3: Outcome)
    requires
        approx(o1, o2),
        approx(o2, o3),
    ensures
        approx(o1, o3),
{
    if let Outcome::Timeout(w) = o1 {
        if let Outcome::Timeout(w2) = o2 {
            lemma_prefix_trans(w.events, w2.events, events_of(o3));
        }
    }
}

pub open spec fn bits(w: Width) -> nat {
    match w {
        Width::W32 => 32,
        Width::W64 => 64,
    }
}

pub open spec fn modulus(w: Width) -> int {
    match w {
        Width::W32 => 0x1_0000_0000,
        Width::W64 => 0x1_0000_0000_0000_0000,
    }
}

pub open spec fn min_int(w: Width) -> int {
    -(modulus(w) / 2)
}

pub open spec fn max_int(w: Width) -> int {
    modulus(w) / 2 - 1
}

pub open spec fn in_range(v: int, w: Width) -> bool {
    min_int(w) <= v <= max_int(w)
}

/// Two's-complement wrap-around of a mathematical integer into `W` bits.
pub open spec fn wrap(v: int, w: Width) -> int {
    (v - min_int(w)) % modulus(w) + min_int(w)
}

pub open spec fn abs(v: int) -> int {
    if v < 0 {
        -v
    } else {
        v
    }
}

/// Division truncating towards zero (Rust/C semantics).
pub open spec fn trunc_div(a: int, b: int) -> int {
    let q = abs(a) / abs(b);
    if (a < 0) == (b < 0) {
        q
    } else {
        -q
    }
}

/// Turn the mathematical result of an arithmetic operation into a value.
pub open spec fn finish(v: int, mode: Mode) -> Ev {
    if in_range(v, mode.width) {
        Ev::Val(v)
    } else {
        match mode.overflow {
            Overflow::Wrap => Ev::Val(wrap(v, mode.width)),
            Overflow::Trap => Ev::Err(Fault::Overflow),
        }
    }
}

pub open spec fn bool_val(b: bool) -> int {
    if b {
        1
    } else {
        0
    }
}

pub open spec fn eval_binop(op: BinOp, a: int, b: int, mode: Mode) -> Ev {
    match op {
        BinOp::Add => finish(a + b, mode),
        BinOp::Sub => finish(a - b, mode),
        BinOp::Mul => finish(a * b, mode),
        BinOp::Div => if b == 0 {
            Ev::Err(Fault::DivByZero)
        } else {
            finish(trunc_div(a, b), mode)
        },
        BinOp::Lt => Ev::Val(bool_val(a < b)),
        BinOp::Le => Ev::Val(bool_val(a <= b)),
        BinOp::Eq => Ev::Val(bool_val(a == b)),
        BinOp::Ne => Ev::Val(bool_val(a != b)),
    }
}

pub open spec fn read_temp(env: Env, t: Temp, w: Width) -> int {
    if env.temps.dom().contains(t) {
        wrap(env.temps[t] as int, w)
    } else {
        0
    }
}

pub open spec fn read_ptr(env: Env, t: Temp) -> Ptr {
    if env.ptrs.dom().contains(t) {
        env.ptrs[t]
    } else {
        Ptr::Null
    }
}

// ----- memory ---------------------------------------------------------------

pub open spec fn block(m: Mem, b: Block) -> Option<Obj> {
    if m.blocks.dom().contains(b) {
        Some(m.blocks[b])
    } else {
        None
    }
}

/// How many words block `b` holds; `0` if it holds a string or nothing.
pub open spec fn words_len(m: Mem, b: Block) -> int {
    match block(m, b) {
        Some(Obj::Words(ws)) => ws.len() as int,
        _ => 0,
    }
}

/// What a place holds; `None` past the end of the words (only an
/// ill-typed program reads there).
pub open spec fn read_loc(m: Mem, l: Loc) -> Option<Val> {
    match block(m, l.block) {
        Some(Obj::Words(ws)) => if l.index < ws.len() {
            Some(ws[l.index as int])
        } else {
            None
        },
        _ => None,
    }
}

/// Write `v` to a place; a place that `read_loc` does not find is left
/// alone.
pub open spec fn write_loc(m: Mem, l: Loc, v: Val) -> Mem {
    match block(m, l.block) {
        Some(Obj::Words(ws)) => if l.index < ws.len() {
            let o = Obj::Words(ws.update(l.index as int, v));
            Mem { blocks: m.blocks.insert(l.block, o), next: m.next }
        } else {
            m
        },
        _ => m,
    }
}

/// The integer of a value; `0` for a pointer or nothing.
pub open spec fn as_int(v: Option<Val>) -> int {
    match v {
        Some(Val::Int(x)) => x,
        _ => 0,
    }
}

/// The pointer of a value; `nil` for an integer or nothing.
pub open spec fn as_ptr(v: Option<Val>) -> Ptr {
    match v {
        Some(Val::Ptr(p)) => p,
        _ => Ptr::Null,
    }
}

pub open spec fn val_sort(v: Val) -> Sort {
    match v {
        Val::Int(_) => Sort::Int,
        Val::Ptr(_) => Sort::Ptr,
    }
}

// ----- expressions ----------------------------------------------------------

pub open spec fn eval(e: Exp, env: Env, mode: Mode) -> Ev
    decreases e,
{
    match e {
        // literals are truncated to the target width
        Exp::Const(c) => Ev::Val(wrap(c as int, mode.width)),
        Exp::Temp(t) => Ev::Val(read_temp(env, t, mode.width)),
        // left operand first
        Exp::BinOp(op, a, b) => match eval(*a, env, mode) {
            Ev::Err(f) => Ev::Err(f),
            Ev::Val(x) => match eval(*b, env, mode) {
                Ev::Err(f) => Ev::Err(f),
                Ev::Val(y) => eval_binop(op, x, y, mode),
            },
        },
        Exp::Load(a) => match eval_addr(*a, env, mode) {
            LEv::Err(f) => Ev::Err(f),
            LEv::Loc(l) => {
                Ev::Val(wrap(as_int(read_loc(env.mem, l)), mode.width))
            },
        },
        Exp::PtrEq(p, q) => match peval(*p, env, mode) {
            PEv::Err(f) => Ev::Err(f),
            PEv::Val(x) => match peval(*q, env, mode) {
                PEv::Err(f) => Ev::Err(f),
                PEv::Val(y) => Ev::Val(bool_val(x == y)),
            },
        },
    }
}

pub open spec fn peval(p: PExp, env: Env, mode: Mode) -> PEv
    decreases p,
{
    match p {
        PExp::Nil => PEv::Val(Ptr::Null),
        PExp::Temp(t) => PEv::Val(read_ptr(env, t)),
        // the literals are the first blocks (`prog::init_env`)
        PExp::Str(k) => PEv::Val(Ptr::Ref(k as nat)),
        PExp::Load(a) => match eval_addr(*a, env, mode) {
            LEv::Err(f) => PEv::Err(f),
            LEv::Loc(l) => PEv::Val(as_ptr(read_loc(env.mem, l))),
        },
    }
}

/// Find a place: evaluate the pointer, then the index; then `nil` is the
/// fault `Nil`, and an index outside the words the fault `Bounds`.  A
/// field's number needs no check: the type checker keeps it inside the
/// record.
pub open spec fn eval_addr(a: Addr, env: Env, mode: Mode) -> LEv
    decreases a,
{
    match a {
        Addr::Field(p, k) => match peval(p, env, mode) {
            PEv::Err(f) => LEv::Err(f),
            PEv::Val(Ptr::Null) => LEv::Err(Fault::Nil),
            PEv::Val(Ptr::Ref(b)) => {
                LEv::Loc(Loc { block: b, index: k as nat })
            },
        },
        Addr::Elem(p, i) => match peval(p, env, mode) {
            PEv::Err(f) => LEv::Err(f),
            PEv::Val(x) => match eval(i, env, mode) {
                Ev::Err(f) => LEv::Err(f),
                Ev::Val(v) => match x {
                    Ptr::Null => LEv::Err(Fault::Nil),
                    Ptr::Ref(b) => if 0 <= v < words_len(env.mem, b) {
                        LEv::Loc(Loc { block: b, index: v as nat })
                    } else {
                        LEv::Err(Fault::Bounds)
                    },
                },
            },
        },
    }
}

pub open spec fn eval_arg(a: Arg, env: Env, mode: Mode) -> VEv {
    match a {
        Arg::Int(e) => match eval(e, env, mode) {
            Ev::Val(v) => VEv::Val(Val::Int(v)),
            Ev::Err(f) => VEv::Err(f),
        },
        Arg::Ptr(p) => match peval(p, env, mode) {
            PEv::Val(x) => VEv::Val(Val::Ptr(x)),
            PEv::Err(f) => VEv::Err(f),
        },
    }
}

/// The arguments, left to right; the first fault wins.
///
/// Opaque, so that proofs about arbitrary statements do not unfold every
/// argument list of their calls; `reveal(eval_args)` gives its meaning.
#[verifier::opaque]
pub open spec fn eval_args(a: Args, env: Env, mode: Mode) -> Evs
    decreases a,
{
    match a {
        Args::Nil => Evs::Vals(Seq::empty()),
        Args::Cons(x, r) => match eval_arg(x, env, mode) {
            VEv::Err(f) => Evs::Err(f),
            VEv::Val(v) => match eval_args(*r, env, mode) {
                Evs::Err(f) => Evs::Err(f),
                Evs::Vals(vs) => Evs::Vals(seq![v] + vs),
            },
        },
    }
}

// ----- updating the state ---------------------------------------------------

/// Opaque, so that proofs about long instruction sequences do not reason
/// about nested map updates; `lemma_set_temp` gives its meaning.
#[verifier::opaque]
pub open spec fn set_temp(env: Env, t: Temp, v: int) -> Env {
    Env {
        temps: env.temps.insert(t, v as i64),
        ptrs: env.ptrs,
        mem: env.mem,
        world: env.world,
    }
}

pub open spec fn set_ptr(env: Env, t: Temp, p: Ptr) -> Env {
    Env {
        temps: env.temps,
        ptrs: env.ptrs.insert(t, p),
        mem: env.mem,
        world: env.world,
    }
}

pub open spec fn with_mem(env: Env, m: Mem) -> Env {
    Env { temps: env.temps, ptrs: env.ptrs, mem: m, world: env.world }
}

/// Assign a value to a temporary; a value of the other sort assigns `0` or
/// `nil`.
pub open spec fn assign(env: Env, d: Dst, v: Val) -> Env {
    match d {
        Dst::Int(t) => set_temp(env, t, as_int(Some(v))),
        Dst::Ptr(t) => set_ptr(env, t, as_ptr(Some(v))),
    }
}

/// Assign a call's result `r` to `d`, if both are there.
pub open spec fn give(env: Env, d: Option<Dst>, r: Option<Val>) -> Env {
    match (d, r) {
        (Some(x), Some(v)) => assign(env, x, v),
        _ => env,
    }
}

/// Bind parameters to values, in order.  (A well-formed program passes one
/// argument of the right sort per parameter; see `wf.rs`.)
pub open spec fn bind(ps: Seq<Dst>, vs: Seq<Val>, env: Env) -> Env
    decreases ps.len(),
{
    if ps.len() == 0 || vs.len() == 0 {
        env
    } else {
        bind(ps.drop_first(), vs.drop_first(), assign(env, ps[0], vs[0]))
    }
}

/// No temporary set, and the memory and world of `env`.
pub open spec fn start(env: Env) -> Env {
    Env {
        temps: Map::empty(),
        ptrs: Map::empty(),
        mem: env.mem,
        world: env.world,
    }
}

/// The state a call of `fun` from `env` starts in: the parameters bound to
/// `vs`, no other temporary, and the caller's memory and world.
pub open spec fn entry(fun: Fun, vs: Seq<Val>, env: Env) -> Env {
    bind(fun.params@, vs, start(env))
}

/// How a call ends after the body of `fun` ended in `env1`: its result is
/// assigned to `d`, if given, and the callee's memory is kept.
pub open spec fn returned(
    fun: Fun,
    env: Env,
    d: Option<Dst>,
    env1: Env,
    mode: Mode,
) -> Outcome {
    match eval_arg(fun.result, env1, mode) {
        VEv::Err(f) => Outcome::Fault(f, env1.world),
        VEv::Val(v) => {
            let back = after(env, env1.mem, env1.world);
            Outcome::Done(give(back, d, Some(v)))
        },
    }
}

// ----- the runtime library --------------------------------------------------

/// How a runtime call ends: it returns, maybe with a value, leaving memory
/// and the world as given, or it ends the program.
pub enum RtRes {
    Ret(Option<Val>, Mem, World),
    Fault(Fault, World),
    Exit(int, World),
}

/// Argument `k`, if there is one.
pub open spec fn arg(vs: Seq<Val>, k: int) -> Option<Val> {
    if 0 <= k < vs.len() {
        Some(vs[k])
    } else {
        None
    }
}

pub open spec fn int_arg(vs: Seq<Val>, k: int) -> int {
    as_int(arg(vs, k))
}

pub open spec fn ptr_arg(vs: Seq<Val>, k: int) -> Ptr {
    as_ptr(arg(vs, k))
}

/// The characters of the string `p` points to; none if it points to no
/// string (only an ill-typed program asks).
pub open spec fn str_of(m: Mem, p: Ptr) -> Seq<u8> {
    match p {
        Ptr::Ref(b) => match block(m, b) {
            Some(Obj::Bytes(s)) => s,
            _ => Seq::empty(),
        },
        Ptr::Null => Seq::empty(),
    }
}

/// Allocate block `m.next`, holding `o`.
pub open spec fn alloc(m: Mem, o: Obj) -> Mem {
    Mem { blocks: m.blocks.insert(m.next, o), next: m.next + 1 }
}

/// Return a pointer to a new block holding `o`.
pub open spec fn ret_new(o: Obj, m: Mem, w: World) -> RtRes {
    RtRes::Ret(Some(Val::Ptr(Ptr::Ref(m.next))), alloc(m, o), w)
}

pub open spec fn ret_int(v: int, m: Mem, w: World) -> RtRes {
    RtRes::Ret(Some(Val::Int(v)), m, w)
}

pub open spec fn emit(w: World, e: Event) -> World {
    World { events: w.events.push(e), input: w.input }
}

/// Lexicographic order of strings, by unsigned bytes: `-1`, `0` or `1`.  A
/// proper prefix comes first.
pub open spec fn compare(a: Seq<u8>, b: Seq<u8>) -> int
    decreases a.len(),
{
    if a.len() == 0 {
        if b.len() == 0 {
            0
        } else {
            -1
        }
    } else if b.len() == 0 {
        1
    } else if a[0] < b[0] {
        -1
    } else if a[0] > b[0] {
        1
    } else {
        compare(a.drop_first(), b.drop_first())
    }
}

/// `n` copies of `v`.
pub open spec fn copies(n: int, v: Val) -> Seq<Val> {
    Seq::new(if n < 0 { 0 } else { n as nat }, |_i: int| v)
}

/// The `Sys` functions: the only ones that touch the outside world.
pub open spec fn sys_call(f: Sys, vs: Seq<Val>, m: Mem, w: World) -> RtRes {
    match f {
        Sys::Print => {
            let out = Event::Out(str_of(m, ptr_arg(vs, 0)));
            RtRes::Ret(None, m, emit(w, out))
        },
        Sys::Flush => RtRes::Ret(None, m, emit(w, Event::Flush)),
        Sys::Getchar => if w.input.len() > 0 {
            let c = w.input[0];
            let w2 = World {
                events: w.events.push(Event::In(Some(c))),
                input: w.input.drop_first(),
            };
            ret_new(Obj::Bytes(seq![c]), m, w2)
        } else {
            ret_new(Obj::Bytes(Seq::empty()), m, emit(w, Event::In(None)))
        },
        Sys::Exit => RtRes::Exit(int_arg(vs, 0), w),
    }
}

/// The `Lib` functions, on strings and integers.
///
/// `size` wraps the length to `W` bits.  In a run that the implementation
/// can complete, every string is shorter than `2^(W-1)` (the heap is
/// capped, `RUNTIME_SPEC.md` §6), so this only makes the model total.
pub open spec fn lib_call(
    f: Lib,
    vs: Seq<Val>,
    m: Mem,
    w: World,
    width: Width,
) -> RtRes {
    let s0 = str_of(m, ptr_arg(vs, 0));
    let s1 = str_of(m, ptr_arg(vs, 1));
    let (i0, i1, i2) = (int_arg(vs, 0), int_arg(vs, 1), int_arg(vs, 2));
    match f {
        Lib::Ord => {
            let c = if s0.len() == 0 { -1 } else { s0[0] as int };
            ret_int(c, m, w)
        },
        Lib::Chr => if 0 <= i0 <= 255 {
            ret_new(Obj::Bytes(seq![i0 as u8]), m, w)
        } else {
            RtRes::Fault(Fault::ChrRange, w)
        },
        Lib::Size => ret_int(wrap(s0.len() as int, width), m, w),
        Lib::Substring => if 0 <= i1 && 0 <= i2 && i1 + i2 <= s0.len() {
            ret_new(Obj::Bytes(s0.subrange(i1, i1 + i2)), m, w)
        } else {
            RtRes::Fault(Fault::SubstringRange, w)
        },
        Lib::Concat => ret_new(Obj::Bytes(s0 + s1), m, w),
        Lib::Not => ret_int(bool_val(i0 == 0), m, w),
        Lib::StringEq => ret_int(bool_val(s0 == s1), m, w),
        Lib::StringCmp => ret_int(compare(s0, s1), m, w),
    }
}

/// The `Alloc` functions: a new block of words.
pub open spec fn alloc_call(f: Alloc, vs: Seq<Val>, m: Mem, w: World) -> RtRes {
    let n = int_arg(vs, 0);
    match f {
        // the values, as they are
        Alloc::Record => ret_new(Obj::Words(vs), m, w),
        Alloc::Array => if n < 0 {
            RtRes::Fault(Fault::NegativeSize, w)
        } else {
            ret_new(Obj::Words(copies(n, Val::Int(int_arg(vs, 1)))), m, w)
        },
        Alloc::ArrayPtr => if n < 0 {
            RtRes::Fault(Fault::NegativeSize, w)
        } else {
            ret_new(Obj::Words(copies(n, Val::Ptr(ptr_arg(vs, 1)))), m, w)
        },
    }
}

/// The runtime library (`RUNTIME_SPEC.md`) on the arguments `vs`.  An
/// argument that is missing or of the wrong sort reads as `0` or `nil`.
///
/// Opaque, so that proofs about arbitrary statements do not unfold every
/// library function; `lemma_rt_events`, `lemma_rt_quiet` and
/// `lemma_rt_frame` give what they need, and `reveal(rt_call)` the rest.
#[verifier::opaque]
pub open spec fn rt_call(
    f: Rt,
    vs: Seq<Val>,
    m: Mem,
    w: World,
    width: Width,
) -> RtRes {
    match f {
        Rt::Sys(g) => sys_call(g, vs, m, w),
        Rt::Lib(g) => lib_call(g, vs, m, w, width),
        Rt::Alloc(g) => alloc_call(g, vs, m, w),
    }
}

/// The temporaries of `env`, with memory `m` and world `w`.
pub open spec fn after(env: Env, m: Mem, w: World) -> Env {
    Env { temps: env.temps, ptrs: env.ptrs, mem: m, world: w }
}

/// A runtime call from `env`, with its result assigned to `d`.  Its calls
/// use no fuel.
pub open spec fn rt_exec(
    f: Rt,
    d: Option<Dst>,
    vs: Seq<Val>,
    env: Env,
    w: Width,
) -> Outcome {
    match rt_call(f, vs, env.mem, env.world, w) {
        RtRes::Ret(r, m, wd) => Outcome::Done(give(after(env, m, wd), d, r)),
        RtRes::Fault(e, wd) => Outcome::Fault(e, wd),
        RtRes::Exit(c, wd) => Outcome::Exit(c, wd),
    }
}

// ----- statements -----------------------------------------------------------

pub open spec fn exec(
    s: Stm,
    env: Env,
    fuel: nat,
    mode: Mode,
    fs: Seq<Fun>,
) -> Outcome
    decreases fuel, s,
{
    match s {
        Stm::Nop => Outcome::Done(env),
        Stm::Break(n) => Outcome::Break(n as nat, env),
        Stm::Move(t, e) => match eval(e, env, mode) {
            Ev::Val(v) => Outcome::Done(set_temp(env, t, v)),
            Ev::Err(f) => Outcome::Fault(f, env.world),
        },
        Stm::PMove(t, p) => match peval(p, env, mode) {
            PEv::Val(x) => Outcome::Done(set_ptr(env, t, x)),
            PEv::Err(f) => Outcome::Fault(f, env.world),
        },
        // the place first, then the value
        Stm::Store(a, v) => match eval_addr(a, env, mode) {
            LEv::Err(f) => Outcome::Fault(f, env.world),
            LEv::Loc(l) => match eval_arg(v, env, mode) {
                VEv::Err(f) => Outcome::Fault(f, env.world),
                VEv::Val(x) => {
                    Outcome::Done(with_mem(env, write_loc(env.mem, l, x)))
                },
            },
        },
        Stm::Seq(a, b) => match exec(*a, env, fuel, mode, fs) {
            Outcome::Done(env1) => exec(*b, env1, fuel, mode, fs),
            // a `break`, a fault or a timeout skips `b`
            o => o,
        },
        Stm::If(c, a, b) => match eval(c, env, mode) {
            Ev::Val(v) => if v != 0 {
                exec(*a, env, fuel, mode, fs)
            } else {
                exec(*b, env, fuel, mode, fs)
            },
            Ev::Err(f) => Outcome::Fault(f, env.world),
        },
        Stm::While(c, b) => match eval(c, env, mode) {
            Ev::Val(v) => if v == 0 {
                Outcome::Done(env)
            } else if fuel == 0 {
                Outcome::Timeout(env.world)
            } else {
                match exec(*b, env, (fuel - 1) as nat, mode, fs) {
                    Outcome::Done(env1) =>
                        exec(s, env1, (fuel - 1) as nat, mode, fs),
                    // `Break(0)` ends this loop; others go on outwards
                    Outcome::Break(n, env1) => if n == 0 {
                        Outcome::Done(env1)
                    } else {
                        Outcome::Break((n - 1) as nat, env1)
                    },
                    o => o,
                }
            },
            Ev::Err(f) => Outcome::Fault(f, env.world),
        },
        // a call uses one unit of fuel; a function not in the table, which a
        // well-formed program does not call, never returns
        Stm::Call(d, k, a) => match eval_args(a, env, mode) {
            Evs::Err(f) => Outcome::Fault(f, env.world),
            Evs::Vals(vs) => if k >= fs.len() || fuel == 0 {
                Outcome::Timeout(env.world)
            } else {
                let fun = fs[k as int];
                match exec(
                    fun.body,
                    entry(fun, vs, env),
                    (fuel - 1) as nat,
                    mode,
                    fs,
                ) {
                    Outcome::Done(env1) => returned(fun, env, d, env1, mode),
                    // no `break` leaves the body of a well-formed program
                    Outcome::Break(_, env1) =>
                        returned(fun, env, d, env1, mode),
                    o => o,
                }
            },
        },
        Stm::RtCall(d, f, a) => match eval_args(a, env, mode) {
            Evs::Err(e) => Outcome::Fault(e, env.world),
            Evs::Vals(vs) => rt_exec(f, d, vs, env, mode.width),
        },
    }
}

// ----- facts about updates --------------------------------------------------

/// Reading after a write: the written temporary reads `v` truncated to `W`
/// bits, and the others read as before.
pub proof fn lemma_set_temp(env: Env, t: Temp, v: int, w: Width)
    requires
        i64::MIN <= v <= i64::MAX,
    ensures
        read_temp(set_temp(env, t, v), t, w) == wrap(v, w),
        forall|r: Temp| r != t
            ==> #[trigger] read_temp(set_temp(env, t, v), r, w)
                == read_temp(env, r, w),
        set_temp(env, t, v).mem == env.mem,
{
    reveal(set_temp);
}

/// Writing an integer temporary changes nothing else.
pub proof fn lemma_set_temp_frame(env: Env, t: Temp, v: int)
    ensures
        set_temp(env, t, v).ptrs == env.ptrs,
        set_temp(env, t, v).mem == env.mem,
        set_temp(env, t, v).world == env.world,
{
    reveal(set_temp);
}

/// Assigning a temporary changes neither memory nor the outside world.
pub proof fn lemma_assign(env: Env, d: Dst, v: Val)
    ensures
        assign(env, d, v).mem == env.mem,
        assign(env, d, v).world == env.world,
{
    reveal(set_temp);
}

pub proof fn lemma_give(env: Env, d: Option<Dst>, r: Option<Val>)
    ensures
        give(env, d, r).mem == env.mem,
        give(env, d, r).world == env.world,
{
    reveal(set_temp);
}

/// Assigning a result to anything but the integer temporary `t` leaves `t`
/// as it was.
pub proof fn lemma_give_temp(
    env: Env,
    d: Option<Dst>,
    r: Option<Val>,
    t: Temp,
    w: Width,
)
    requires
        d != Some(Dst::Int(t)),
    ensures
        read_temp(give(env, d, r), t, w) == read_temp(env, t, w),
{
    reveal(set_temp);
}

proof fn lemma_bind_world(ps: Seq<Dst>, vs: Seq<Val>, env: Env)
    ensures
        bind(ps, vs, env).mem == env.mem,
        bind(ps, vs, env).world == env.world,
    decreases ps.len(),
{
    if ps.len() > 0 && vs.len() > 0 {
        lemma_assign(env, ps[0], vs[0]);
        let env1 = assign(env, ps[0], vs[0]);
        lemma_bind_world(ps.drop_first(), vs.drop_first(), env1);
    }
}

/// A call starts with the caller's memory and world.
pub proof fn lemma_entry_world(fun: Fun, vs: Seq<Val>, env: Env)
    ensures
        entry(fun, vs, env).mem == env.mem,
        entry(fun, vs, env).world == env.world,
{
    lemma_bind_world(fun.params@, vs, start(env));
}

/// A call that returns has the events its callee's body ended with.
pub proof fn lemma_returned_events(
    fun: Fun,
    env: Env,
    d: Option<Dst>,
    env1: Env,
    mode: Mode,
)
    ensures
        events_of(returned(fun, env, d, env1, mode)) == env1.world.events,
{
    if let VEv::Val(v) = eval_arg(fun.result, env1, mode) {
        lemma_give(after(env, env1.mem, env1.world), d, Some(v));
    }
}

/// The world a runtime call leaves.
pub open spec fn rt_world(r: RtRes) -> World {
    match r {
        RtRes::Ret(_, _, w) => w,
        RtRes::Fault(_, w) => w,
        RtRes::Exit(_, w) => w,
    }
}

/// A runtime call adds at most one event.
pub proof fn lemma_rt_events(
    f: Rt,
    vs: Seq<Val>,
    m: Mem,
    w: World,
    width: Width,
)
    ensures
        prefix(w.events, rt_world(rt_call(f, vs, m, w, width)).events),
{
    reveal(rt_call);
    match f {
        Rt::Sys(Sys::Print) => {
            lemma_prefix_push(w.events, Event::Out(str_of(m, ptr_arg(vs, 0))));
        },
        Rt::Sys(Sys::Flush) => lemma_prefix_push(w.events, Event::Flush),
        Rt::Sys(Sys::Getchar) => {
            if w.input.len() > 0 {
                lemma_prefix_push(w.events, Event::In(Some(w.input[0])));
            } else {
                lemma_prefix_push(w.events, Event::In(None));
            }
        },
        _ => {},
    }
}

/// Only the `Sys` functions touch the outside world: the others leave its
/// events and its input as they are.
pub proof fn lemma_rt_quiet(
    f: Rt,
    vs: Seq<Val>,
    m: Mem,
    w: World,
    width: Width,
)
    requires
        !(f is Sys),
    ensures
        rt_world(rt_call(f, vs, m, w, width)) == w,
{
    reveal(rt_call);
}

/// The runtime changes no block it did not allocate: every block below
/// `m.next` holds what it held, and new blocks come after them.
pub proof fn lemma_rt_frame(
    f: Rt,
    vs: Seq<Val>,
    m: Mem,
    w: World,
    width: Width,
)
    ensures
        rt_call(f, vs, m, w, width) matches RtRes::Ret(_, m2, _) ==> {
            &&& m.next <= m2.next
            &&& forall|b: Block|
                b < m.next ==> #[trigger] block(m2, b) == block(m, b)
        },
{
    reveal(rt_call);
    assert forall|o: Obj, b: Block|
        b < m.next implies #[trigger] block(alloc(m, o), b) == block(m, b) by {}
}

/// A runtime call followed by the assignment of its result adds at most
/// one event.
pub proof fn lemma_rt_exec_events(
    f: Rt,
    d: Option<Dst>,
    vs: Seq<Val>,
    env: Env,
    w: Width,
)
    ensures
        prefix(env.world.events, events_of(rt_exec(f, d, vs, env, w))),
{
    lemma_rt_events(f, vs, env.mem, env.world, w);
    if let RtRes::Ret(r, m, wd) = rt_call(f, vs, env.mem, env.world, w) {
        lemma_give(after(env, m, wd), d, r);
    }
}

// ----- expressions that cannot fault ---------------------------------------

/// Operators that never fault in `mode`: comparisons always, `+ - *` when
/// overflow wraps, `/` never (division by zero).
pub open spec fn op_total(op: BinOp, mode: Mode) -> bool {
    match op {
        BinOp::Add | BinOp::Sub | BinOp::Mul => mode.overflow == Overflow::Wrap,
        BinOp::Div => false,
        _ => true,
    }
}

/// A pointer expression that cannot fault: anything but a load (whose
/// pointer may be `nil`).
pub open spec fn ptotal(p: PExp) -> bool {
    !(p is Load)
}

/// `e` evaluates to a value in every state.  Rules that drop an operand
/// (`x * 0 -> 0`, `x - x -> 0`) require it, so as not to drop a fault.
/// A load is never total: its pointer may be `nil`, or its index outside
/// the array.
pub open spec fn total(e: Exp, mode: Mode) -> bool
    decreases e,
{
    match e {
        Exp::Const(_) => true,
        Exp::Temp(_) => true,
        Exp::BinOp(op, a, b) =>
            op_total(op, mode) && total(*a, mode) && total(*b, mode),
        Exp::Load(_) => false,
        Exp::PtrEq(p, q) => ptotal(*p) && ptotal(*q),
    }
}

fn is_ptotal(p: &PExp) -> (r: bool)
    ensures
        r == ptotal(*p),
{
    !matches!(p, PExp::Load(_))
}

pub fn is_total(e: &Exp, mode: Mode) -> (r: bool)
    ensures
        r == total(*e, mode),
    decreases *e,
{
    match e {
        Exp::Const(_) => true,
        Exp::Temp(_) => true,
        Exp::BinOp(op, a, b) => {
            let op_ok = match op {
                BinOp::Add | BinOp::Sub | BinOp::Mul =>
                    matches!(mode.overflow, Overflow::Wrap),
                BinOp::Div => false,
                _ => true,
            };
            op_ok && is_total(a, mode) && is_total(b, mode)
        },
        Exp::Load(_) => false,
        Exp::PtrEq(p, q) => is_ptotal(p) && is_ptotal(q),
    }
}

/// `c` is in the range of `w` (so the literal is not truncated).
pub fn fits(c: i64, w: Width) -> (r: bool)
    ensures
        r == in_range(c as int, w),
{
    match w {
        Width::W32 => (-0x8000_0000..=0x7fff_ffff).contains(&c),
        Width::W64 => true,
    }
}

// ----- basic facts --------------------------------------------------------

pub proof fn lemma_wrap_in_range(v: int, w: Width)
    ensures
        in_range(wrap(v, w), w),
{
}

pub proof fn lemma_wrap_id(v: int, w: Width)
    requires
        in_range(v, w),
    ensures
        wrap(v, w) == v,
{
    vstd::arithmetic::div_mod::lemma_small_mod(
        (v - min_int(w)) as nat,
        modulus(w) as nat,
    );
}

/// With wrapping overflow, `finish` is `wrap`.
pub proof fn lemma_finish_wrap(v: int, mode: Mode)
    requires
        mode.overflow == Overflow::Wrap,
    ensures
        finish(v, mode) == Ev::Val(wrap(v, mode.width)),
{
    if in_range(v, mode.width) {
        lemma_wrap_id(v, mode.width);
    }
}

pub proof fn lemma_eval_in_range(e: Exp, env: Env, mode: Mode)
    ensures
        eval(e, env, mode) matches Ev::Val(v) ==> in_range(v, mode.width),
    decreases e,
{
    let w = mode.width;
    match e {
        Exp::Const(c) => lemma_wrap_in_range(c as int, w),
        Exp::Temp(t) => {
            if env.temps.dom().contains(t) {
                lemma_wrap_in_range(env.temps[t] as int, w);
            }
        },
        Exp::BinOp(op, a, b) => {
            lemma_eval_in_range(*a, env, mode);
            lemma_eval_in_range(*b, env, mode);
            if let Ev::Val(x) = eval(*a, env, mode) {
                if let Ev::Val(y) = eval(*b, env, mode) {
                    lemma_wrap_in_range(x + y, w);
                    lemma_wrap_in_range(x - y, w);
                    lemma_wrap_in_range(x * y, w);
                    if y != 0 {
                        lemma_wrap_in_range(trunc_div(x, y), w);
                    }
                }
            }
        },
        Exp::Load(a) => {
            if let LEv::Loc(l) = eval_addr(*a, env, mode) {
                lemma_wrap_in_range(as_int(read_loc(env.mem, l)), w);
            }
        },
        Exp::PtrEq(_, _) => {},
    }
}

pub proof fn lemma_total_val(e: Exp, env: Env, mode: Mode)
    requires
        total(e, mode),
    ensures
        eval(e, env, mode) is Val,
    decreases e,
{
    match e {
        Exp::BinOp(op, a, b) => {
            lemma_total_val(*a, env, mode);
            lemma_total_val(*b, env, mode);
        },
        Exp::PtrEq(p, q) => {
            assert(peval(*p, env, mode) is Val);
            assert(peval(*q, env, mode) is Val);
        },
        _ => {},
    }
}

/// The state a run ends in, when it finishes normally or by a `break`.
pub open spec fn end_env(o: Outcome) -> Option<Env> {
    match o {
        Outcome::Done(env) => Some(env),
        Outcome::Break(_, env) => Some(env),
        _ => None,
    }
}

/// A statement that does not assign `t` leaves it as it was.
pub proof fn lemma_no_write(
    s: Stm,
    t: Temp,
    env: Env,
    fuel: nat,
    mode: Mode,
    fs: Seq<Fun>,
)
    requires
        !writes(s, t),
    ensures
        end_env(exec(s, env, fuel, mode, fs)) matches Some(env2)
            ==> read_temp(env2, t, mode.width)
            == read_temp(env, t, mode.width),
    decreases fuel, s,
{
    let w = mode.width;
    match s {
        Stm::Move(d, e) => {
            lemma_eval_in_range(e, env, mode);
            if let Ev::Val(v) = eval(e, env, mode) {
                lemma_set_temp(env, d, v, w);
            }
        },
        Stm::Seq(a, b) => {
            lemma_no_write(*a, t, env, fuel, mode, fs);
            if let Outcome::Done(env1) = exec(*a, env, fuel, mode, fs) {
                lemma_no_write(*b, t, env1, fuel, mode, fs);
            }
        },
        Stm::If(_, a, b) => {
            lemma_no_write(*a, t, env, fuel, mode, fs);
            lemma_no_write(*b, t, env, fuel, mode, fs);
        },
        Stm::While(c, b) => {
            if fuel > 0 {
                let f1 = (fuel - 1) as nat;
                lemma_no_write(*b, t, env, f1, mode, fs);
                if let Outcome::Done(env1) = exec(*b, env, f1, mode, fs) {
                    lemma_no_write(s, t, env1, f1, mode, fs);
                }
            }
        },
        Stm::Call(d, k, a) => {
            // the callee has temporaries of its own; only `d` changes here
            if let Evs::Vals(vs) = eval_args(a, env, mode) {
                if k < fs.len() && fuel > 0 {
                    let fun = fs[k as int];
                    let env0 = entry(fun, vs, env);
                    let o = exec(fun.body, env0, (fuel - 1) as nat, mode, fs);
                    if let Some(env1) = end_env(o) {
                        if let VEv::Val(v) = eval_arg(fun.result, env1, mode) {
                            let back = after(env, env1.mem, env1.world);
                            lemma_give_temp(back, d, Some(v), t, w);
                        }
                    }
                }
            }
        },
        Stm::RtCall(d, f, a) => {
            if let Evs::Vals(vs) = eval_args(a, env, mode) {
                let res = rt_call(f, vs, env.mem, env.world, w);
                if let RtRes::Ret(r, m, wd) = res {
                    lemma_give_temp(after(env, m, wd), d, r, t, w);
                }
            }
        },
        _ => {},
    }
}

/// A run never takes back events: it ends with the events it started with,
/// and maybe more.
pub proof fn lemma_events_grow(
    s: Stm,
    env: Env,
    fuel: nat,
    mode: Mode,
    fs: Seq<Fun>,
)
    ensures
        prefix(env.world.events, events_of(exec(s, env, fuel, mode, fs))),
    decreases fuel, s,
{
    let ev = env.world.events;
    match s {
        Stm::Move(t, e) => {
            if let Ev::Val(v) = eval(e, env, mode) {
                lemma_set_temp_frame(env, t, v);
            }
        },
        Stm::Seq(a, b) => {
            lemma_events_grow(*a, env, fuel, mode, fs);
            if let Outcome::Done(env1) = exec(*a, env, fuel, mode, fs) {
                lemma_events_grow(*b, env1, fuel, mode, fs);
                lemma_prefix_trans(
                    ev,
                    env1.world.events,
                    events_of(exec(*b, env1, fuel, mode, fs)),
                );
            }
        },
        Stm::If(_, a, b) => {
            lemma_events_grow(*a, env, fuel, mode, fs);
            lemma_events_grow(*b, env, fuel, mode, fs);
        },
        Stm::While(c, b) => {
            if fuel > 0 {
                let f1 = (fuel - 1) as nat;
                lemma_events_grow(*b, env, f1, mode, fs);
                if let Outcome::Done(env1) = exec(*b, env, f1, mode, fs) {
                    lemma_events_grow(s, env1, f1, mode, fs);
                    lemma_prefix_trans(
                        ev,
                        env1.world.events,
                        events_of(exec(s, env1, f1, mode, fs)),
                    );
                }
            }
        },
        Stm::Call(d, k, a) => {
            if let Evs::Vals(vs) = eval_args(a, env, mode) {
                if k < fs.len() && fuel > 0 {
                    let fun = fs[k as int];
                    let env0 = entry(fun, vs, env);
                    lemma_entry_world(fun, vs, env);
                    lemma_events_grow(
                        fun.body,
                        env0,
                        (fuel - 1) as nat,
                        mode,
                        fs,
                    );
                    if let Some(env1) = end_env(
                        exec(fun.body, env0, (fuel - 1) as nat, mode, fs),
                    ) {
                        if let VEv::Val(v) = eval_arg(fun.result, env1, mode) {
                            let back = after(env, env1.mem, env1.world);
                            lemma_give(back, d, Some(v));
                        }
                    }
                }
            }
        },
        Stm::RtCall(d, f, a) => {
            if let Evs::Vals(vs) = eval_args(a, env, mode) {
                lemma_rt_exec_events(f, d, vs, env, mode.width);
            }
        },
        _ => {},
    }
}

/// More fuel never loses progress: a finished run stays the same, and a run
/// that ran out of fuel gets at least as far.
pub proof fn lemma_exec_mono(
    s: Stm,
    env: Env,
    f1: nat,
    f2: nat,
    mode: Mode,
    fs: Seq<Fun>,
)
    requires
        f1 <= f2,
    ensures
        approx(exec(s, env, f1, mode, fs), exec(s, env, f2, mode, fs)),
    decreases f1, s,
{
    match s {
        Stm::Seq(a, b) => {
            lemma_exec_mono(*a, env, f1, f2, mode, fs);
            match exec(*a, env, f1, mode, fs) {
                Outcome::Done(env1) =>
                    lemma_exec_mono(*b, env1, f1, f2, mode, fs),
                Outcome::Timeout(w) => {
                    // the rest after `a` only adds events
                    if let Outcome::Done(env2) = exec(*a, env, f2, mode, fs) {
                        lemma_events_grow(*b, env2, f2, mode, fs);
                        lemma_prefix_trans(
                            w.events,
                            env2.world.events,
                            events_of(exec(*b, env2, f2, mode, fs)),
                        );
                    }
                },
                _ => {},
            }
        },
        Stm::If(c, a, b) => {
            lemma_exec_mono(*a, env, f1, f2, mode, fs);
            lemma_exec_mono(*b, env, f1, f2, mode, fs);
        },
        Stm::While(c, b) => {
            if let Ev::Val(v) = eval(c, env, mode) {
                if v != 0 {
                    lemma_events_grow(s, env, f2, mode, fs);
                    if f1 > 0 {
                        let (g1, g2) = ((f1 - 1) as nat, (f2 - 1) as nat);
                        lemma_exec_mono(*b, env, g1, g2, mode, fs);
                        match exec(*b, env, g1, mode, fs) {
                            Outcome::Done(env1) =>
                                lemma_exec_mono(s, env1, g1, g2, mode, fs),
                            Outcome::Timeout(w) => {
                                // the rest of the loop only adds events
                                if let Outcome::Done(env2) = exec(
                                    *b,
                                    env,
                                    g2,
                                    mode,
                                    fs,
                                ) {
                                    lemma_events_grow(s, env2, g2, mode, fs);
                                    lemma_prefix_trans(
                                        w.events,
                                        env2.world.events,
                                        events_of(exec(s, env2, g2, mode, fs)),
                                    );
                                }
                            },
                            _ => {},
                        }
                    }
                }
            }
        },
        Stm::Call(d, k, a) => {
            lemma_events_grow(s, env, f2, mode, fs);
            if let Evs::Vals(vs) = eval_args(a, env, mode) {
                if k < fs.len() && f1 > 0 {
                    let fun = fs[k as int];
                    let env0 = entry(fun, vs, env);
                    let (g1, g2) = ((f1 - 1) as nat, (f2 - 1) as nat);
                    lemma_exec_mono(fun.body, env0, g1, g2, mode, fs);
                    if let Outcome::Timeout(w) = exec(
                        fun.body,
                        env0,
                        g1,
                        mode,
                        fs,
                    ) {
                        // returning only adds the callee's events
                        if let Some(env2) = end_env(
                            exec(fun.body, env0, g2, mode, fs),
                        ) {
                            let r = eval_arg(fun.result, env2, mode);
                            if let VEv::Val(v) = r {
                                let back = after(env, env2.mem, env2.world);
                                lemma_give(back, d, Some(v));
                            }
                        }
                    }
                }
            }
        },
        _ => {},
    }
}

} // verus!
