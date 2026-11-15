//! The IR of the optimiser and of code generation: Appel's Tree IR, with
//! simplifications for verification.
//!
//! Control flow is structured (`If`, `While`, `Break`).  Expressions are pure,
//! and a call is a statement.  Integers (`Exp`) and pointers (`PExp`) are two
//! sorts, and there is no pointer arithmetic.

use alloc::boxed::Box;
use alloc::vec::Vec;
use vstd::prelude::*;

verus! {

/// A temporary (virtual register).  Integer and pointer temporaries are
/// numbered separately: `Exp::Temp(t)` and `PExp::Temp(t)` are different
/// temporaries.
pub type Temp = u32;

/// A function: an index into the program's table.
pub type FunId = u32;

#[derive(Clone, Copy, Debug)]
pub enum BinOp {
    Add,
    Sub,
    Mul,
    /// Signed division, truncating towards zero.
    Div,
    Lt,
    Le,
    Eq,
    Ne,
}

/// Integer expressions.
#[derive(Debug)]
pub enum Exp {
    Const(i64),
    Temp(Temp),
    BinOp(BinOp, Box<Exp>, Box<Exp>),
    /// An integer read from memory.
    Load(Box<Addr>),
    /// `1` if the two pointers are equal, `0` otherwise: `=` on records and
    /// arrays.  (Strings are compared by content, with `StringEq`.)
    PtrEq(Box<PExp>, Box<PExp>),
}

/// Pointer expressions: `nil`, records, arrays and strings.  Pointers can
/// only be compared (`PtrEq`), stored and passed on.
#[derive(Debug)]
pub enum PExp {
    /// `nil`.
    Nil,
    Temp(Temp),
    /// String literal `k` of the program's table.
    Str(u32),
    /// A pointer read from memory.
    Load(Box<Addr>),
}

/// A place in memory.
#[derive(Debug)]
pub enum Addr {
    /// Field `k` of the record `p` points to.
    Field(PExp, u32),
    /// Element `i` of the array `p` points to.
    Elem(PExp, Exp),
}

/// The sort of an expression or a temporary.
#[derive(Clone, Copy, Debug)]
pub enum Sort {
    Int,
    Ptr,
}

/// An expression of either sort: an argument, a value stored to memory,
/// or a function's result.
#[derive(Debug)]
pub enum Arg {
    Int(Exp),
    Ptr(PExp),
}

/// A temporary of either sort: where a call puts its result, or a
/// parameter.
#[derive(Clone, Copy, Debug)]
pub enum Dst {
    Int(Temp),
    Ptr(Temp),
}

/// A function of the runtime library (`RUNTIME_SPEC.md`), of one of three
/// kinds.  Only lowering calls `Lib::StringEq`, `Lib::StringCmp` and the
/// `Alloc` functions; the others are Tiger's standard library.
#[derive(Clone, Copy, Debug)]
pub enum Rt {
    /// Dealings with the operating system: input, output, and the end of
    /// the program.  Only these produce events.
    Sys(Sys),
    /// Support functions on values: Tiger's string functions and `not`,
    /// and the string comparisons.
    Lib(Lib),
    /// Creating a record or an array.  Code generation may expand these
    /// into an allocation and stores, for LLVM to optimise.
    Alloc(Alloc),
}

#[derive(Clone, Copy, Debug)]
pub enum Sys {
    /// `print(s)`: write `s` to standard output.
    Print,
    /// `flush()`: flush standard output.
    Flush,
    /// `getchar()`: read a character from standard input; `""` at the end
    /// of the input.
    Getchar,
    /// `exit(i)`: end the program with code `i`.
    Exit,
}

#[derive(Clone, Copy, Debug)]
pub enum Lib {
    /// `ord(s)`: the first character of `s`, or `-1` if `s` is empty.
    Ord,
    /// `chr(i)`: the string of the one character `i`.
    Chr,
    /// `size(s)`: the number of characters of `s`.
    Size,
    /// `substring(s, f, n)`: the `n` characters of `s` from position `f`.
    Substring,
    /// `concat(a, b)`.
    Concat,
    /// `not(i)`: `1` if `i` is `0`, `0` otherwise.
    Not,
    /// `string_eq(a, b)`: `1` if `a` and `b` have the same characters, `0`
    /// otherwise.  (`=` and `<>` on strings.)
    StringEq,
    /// `string_cmp(a, b)`: `-1`, `0` or `1` as `a` comes before, equals or
    /// comes after `b` in lexicographic order.  (`<`, `<=`, `>`, `>=` on
    /// strings.)
    StringCmp,
}

#[derive(Clone, Copy, Debug)]
pub enum Alloc {
    /// `record(v0, ..., vn-1)`: a new record holding these values, of
    /// either sort.
    Record,
    /// `init_array(n, v)`: a new array of `n` copies of the integer `v`.
    Array,
    /// `init_array_ptr(n, p)`: a new array of `n` copies of the pointer
    /// `p`.  (Two functions, so that no argument changes sort.)
    ArrayPtr,
}

/// The sorts of a runtime function's parameters.  (`Alloc::Record` takes
/// any number of either sort; see `rt_args_ok`.)
pub open spec fn rt_params(f: Rt) -> Seq<Sort> {
    match f {
        Rt::Sys(Sys::Print) => seq![Sort::Ptr],
        Rt::Sys(Sys::Exit) => seq![Sort::Int],
        Rt::Sys(_) => Seq::empty(),
        Rt::Lib(Lib::Chr) | Rt::Lib(Lib::Not) => seq![Sort::Int],
        Rt::Lib(Lib::Substring) => seq![Sort::Ptr, Sort::Int, Sort::Int],
        Rt::Lib(Lib::Concat) => seq![Sort::Ptr, Sort::Ptr],
        Rt::Lib(Lib::StringEq) => seq![Sort::Ptr, Sort::Ptr],
        Rt::Lib(Lib::StringCmp) => seq![Sort::Ptr, Sort::Ptr],
        Rt::Lib(_) => seq![Sort::Ptr],
        Rt::Alloc(Alloc::Record) => Seq::empty(),
        Rt::Alloc(Alloc::Array) => seq![Sort::Int, Sort::Int],
        Rt::Alloc(Alloc::ArrayPtr) => seq![Sort::Int, Sort::Ptr],
    }
}

/// Arguments of the sorts `ss` suit `f`.
pub open spec fn rt_args_ok(f: Rt, ss: Seq<Sort>) -> bool {
    match f {
        Rt::Alloc(Alloc::Record) => true,
        _ => ss == rt_params(f),
    }
}

/// The sort of a runtime function's result, if it has one.
pub open spec fn rt_result(f: Rt) -> Option<Sort> {
    match f {
        Rt::Sys(Sys::Getchar) => Some(Sort::Ptr),
        Rt::Sys(_) => None,
        Rt::Lib(Lib::Chr) | Rt::Lib(Lib::Substring) | Rt::Lib(Lib::Concat) => {
            Some(Sort::Ptr)
        },
        Rt::Lib(_) => Some(Sort::Int),
        Rt::Alloc(_) => Some(Sort::Ptr),
    }
}

/// The arguments of a call.  A list rather than a `Vec`, so that argument
/// lists with the same elements are equal, as for `Exp`.
#[derive(Debug)]
pub enum Args {
    Nil,
    Cons(Arg, Box<Args>),
}

#[derive(Debug)]
pub enum Stm {
    Nop,
    Move(Temp, Exp),
    /// Assign a pointer temporary.
    PMove(Temp, PExp),
    /// `Store(a, v)` writes `v` to the place `a`.
    Store(Addr, Arg),
    Seq(Box<Stm>, Box<Stm>),
    /// Runs the first branch when the condition is non-zero.
    If(Exp, Box<Stm>, Box<Stm>),
    /// Runs the body while the condition is non-zero.
    While(Exp, Box<Stm>),
    /// `Break(n)` leaves the `n + 1` innermost enclosing `While`s.  Tiger's
    /// `break` is `Break(0)`, unless lowering has put IR loops of its own
    /// between the `break` and its Tiger loop: a `break` in a `while`
    /// condition belongs to the enclosing loop, but the statements of the
    /// condition run inside the `while`'s IR loop, so it becomes `Break(1)`.
    /// The type checker rejects a `break` outside a loop.
    Break(u32),
    /// `Call(d, f, args)` evaluates `args` left to right, runs function
    /// `f` on them, and assigns its result to `d`, if given.
    Call(Option<Dst>, FunId, Args),
    /// `RtCall(d, f, args)`: a call of the runtime library, which assigns
    /// its result, if it has one, to `d`, if given.
    RtCall(Option<Dst>, Rt, Args),
}

/// A function.  It runs `body` with its parameters bound to the arguments
/// and no other temporaries, then evaluates `result`.
#[derive(Debug)]
pub struct Fun {
    pub params: Vec<Dst>,
    pub body: Stm,
    pub result: Arg,
}

/// A program: its string literals, indexed by `PExp::Str`, its functions,
/// indexed by `FunId`, and its main statement.
#[derive(Debug)]
pub struct Prog {
    pub strs: Vec<Vec<u8>>,
    pub funs: Vec<Fun>,
    pub main: Stm,
}

// ----- size: the code-size measure the growth theorems are stated in ------

/// Number of IR nodes in an expression.
pub open spec fn size_e(e: Exp) -> nat
    decreases e,
{
    match e {
        Exp::Const(_) => 1,
        Exp::Temp(_) => 1,
        Exp::BinOp(_, a, b) => 1 + size_e(*a) + size_e(*b),
        Exp::Load(a) => 1 + size_a(*a),
        Exp::PtrEq(p, q) => 1 + size_p(*p) + size_p(*q),
    }
}

pub open spec fn size_p(p: PExp) -> nat
    decreases p,
{
    match p {
        PExp::Load(a) => 1 + size_a(*a),
        _ => 1,
    }
}

/// An address is part of the load or store that uses it.
pub open spec fn size_a(a: Addr) -> nat
    decreases a,
{
    match a {
        Addr::Field(p, _) => size_p(p),
        Addr::Elem(p, i) => size_p(p) + size_e(i),
    }
}

pub open spec fn size_arg(a: Arg) -> nat {
    match a {
        Arg::Int(e) => size_e(e),
        Arg::Ptr(p) => size_p(p),
    }
}

pub open spec fn size_args(a: Args) -> nat
    decreases a,
{
    match a {
        Args::Nil => 0,
        Args::Cons(x, r) => size_arg(x) + size_args(*r),
    }
}

/// Number of IR nodes in a statement.  `Nop` and `Seq` are glue and emit no
/// code, so they count zero.
pub open spec fn size(s: Stm) -> nat
    decreases s,
{
    match s {
        Stm::Nop => 0,
        Stm::Move(_, e) => 1 + size_e(e),
        Stm::PMove(_, p) => 1 + size_p(p),
        Stm::Store(a, v) => 1 + size_a(a) + size_arg(v),
        Stm::Seq(a, b) => size(*a) + size(*b),
        Stm::If(c, a, b) => 1 + size_e(c) + size(*a) + size(*b),
        Stm::While(c, b) => 1 + size_e(c) + size(*b),
        Stm::Break(_) => 1,
        Stm::Call(_, _, a) => 1 + size_args(a),
        Stm::RtCall(_, _, a) => 1 + size_args(a),
    }
}

/// Number of loops in a statement.
pub open spec fn loops(s: Stm) -> nat
    decreases s,
{
    match s {
        Stm::Seq(a, b) => loops(*a) + loops(*b),
        Stm::If(_, a, b) => loops(*a) + loops(*b),
        Stm::While(_, b) => 1 + loops(*b),
        _ => 0,
    }
}

pub open spec fn loop_free(s: Stm) -> bool {
    loops(s) == 0
}

/// `s` contains an assignment to the integer temporary `t`.
pub open spec fn writes(s: Stm, t: Temp) -> bool
    decreases s,
{
    match s {
        Stm::Move(d, _) => d == t,
        Stm::Call(d, _, _) => d == Some(Dst::Int(t)),
        Stm::RtCall(d, _, _) => d == Some(Dst::Int(t)),
        Stm::Seq(a, b) => writes(*a, t) || writes(*b, t),
        Stm::If(_, a, b) => writes(*a, t) || writes(*b, t),
        Stm::While(_, b) => writes(*b, t),
        _ => false,
    }
}

pub open spec fn max(a: nat, b: nat) -> nat {
    if a >= b {
        a
    } else {
        b
    }
}

/// How many enclosing loops the `break`s of `s` need: `Break(n)` needs
/// `n + 1`, and a `While` provides one.
pub open spec fn break_depth(s: Stm) -> nat
    decreases s,
{
    match s {
        Stm::Break(n) => n as nat + 1,
        Stm::Seq(a, b) => max(break_depth(*a), break_depth(*b)),
        Stm::If(_, a, b) => max(break_depth(*a), break_depth(*b)),
        Stm::While(_, b) => if break_depth(*b) > 0 {
            (break_depth(*b) - 1) as nat
        } else {
            0
        },
        _ => 0,
    }
}

pub open spec fn arg_sort(a: Arg) -> Sort {
    match a {
        Arg::Int(_) => Sort::Int,
        Arg::Ptr(_) => Sort::Ptr,
    }
}

pub open spec fn dst_sort(d: Dst) -> Sort {
    match d {
        Dst::Int(_) => Sort::Int,
        Dst::Ptr(_) => Sort::Ptr,
    }
}

/// The sorts of the arguments, in order.
pub open spec fn arg_sorts(a: Args) -> Seq<Sort>
    decreases a,
{
    match a {
        Args::Nil => Seq::empty(),
        Args::Cons(x, r) => seq![arg_sort(x)] + arg_sorts(*r),
    }
}

pub open spec fn param_sorts(ps: Seq<Dst>) -> Seq<Sort> {
    ps.map_values(|d: Dst| dst_sort(d))
}

/// `d`, if given, can take a result of sort `r`: a call can drop its
/// result, but not assign one it does not have.
pub open spec fn dst_fits(d: Option<Dst>, r: Option<Sort>) -> bool {
    match d {
        Some(x) => r == Some(dst_sort(x)),
        None => true,
    }
}

/// Every call in `s` names a function of `fs`, passes one argument of the
/// right sort per parameter, and assigns the result to a temporary of its
/// sort, if to any.
pub open spec fn calls_ok(s: Stm, fs: Seq<Fun>) -> bool
    decreases s,
{
    match s {
        Stm::Call(d, k, a) => {
            &&& (k as int) < fs.len()
            &&& arg_sorts(a) == param_sorts(fs[k as int].params@)
            &&& dst_fits(d, Some(arg_sort(fs[k as int].result)))
        },
        Stm::RtCall(d, f, a) => {
            rt_args_ok(f, arg_sorts(a)) && dst_fits(d, rt_result(f))
        },
        Stm::Seq(a, b) => calls_ok(*a, fs) && calls_ok(*b, fs),
        Stm::If(_, a, b) => calls_ok(*a, fs) && calls_ok(*b, fs),
        Stm::While(_, b) => calls_ok(*b, fs),
        _ => true,
    }
}

pub open spec fn mk_bin(op: BinOp, a: Exp, b: Exp) -> Exp {
    Exp::BinOp(op, Box::new(a), Box::new(b))
}

// ----- executable helpers ------------------------------------------------

pub fn binop_eq(a: BinOp, b: BinOp) -> (r: bool)
    ensures
        r == (a == b),
{
    matches!(
        (a, b),
        (BinOp::Add, BinOp::Add)
            | (BinOp::Sub, BinOp::Sub)
            | (BinOp::Mul, BinOp::Mul)
            | (BinOp::Div, BinOp::Div)
            | (BinOp::Lt, BinOp::Lt)
            | (BinOp::Le, BinOp::Le)
            | (BinOp::Eq, BinOp::Eq)
            | (BinOp::Ne, BinOp::Ne)
    )
}

/// Structural equality, as far as the simplifier needs it: expressions
/// that read memory or compare pointers are never reported equal.
pub fn exp_eq(a: &Exp, b: &Exp) -> (r: bool)
    ensures
        r ==> *a == *b,
    decreases *a,
{
    match (a, b) {
        (Exp::Const(x), Exp::Const(y)) => *x == *y,
        (Exp::Temp(x), Exp::Temp(y)) => *x == *y,
        (Exp::BinOp(o1, x1, y1), Exp::BinOp(o2, x2, y2)) => {
            binop_eq(*o1, *o2) && exp_eq(x1, x2) && exp_eq(y1, y2)
        },
        _ => false,
    }
}

pub fn copy_exp(e: &Exp) -> (r: Exp)
    ensures
        r == *e,
    decreases *e,
{
    match e {
        Exp::Const(c) => Exp::Const(*c),
        Exp::Temp(t) => Exp::Temp(*t),
        Exp::BinOp(op, a, b) => Exp::BinOp(
            *op,
            Box::new(copy_exp(a)),
            Box::new(copy_exp(b)),
        ),
        Exp::Load(a) => Exp::Load(Box::new(copy_addr(a))),
        Exp::PtrEq(p, q) => Exp::PtrEq(
            Box::new(copy_pexp(p)),
            Box::new(copy_pexp(q)),
        ),
    }
}

pub fn copy_pexp(p: &PExp) -> (r: PExp)
    ensures
        r == *p,
    decreases *p,
{
    match p {
        PExp::Nil => PExp::Nil,
        PExp::Temp(t) => PExp::Temp(*t),
        PExp::Str(k) => PExp::Str(*k),
        PExp::Load(a) => PExp::Load(Box::new(copy_addr(a))),
    }
}

pub fn copy_addr(a: &Addr) -> (r: Addr)
    ensures
        r == *a,
    decreases *a,
{
    match a {
        Addr::Field(p, k) => Addr::Field(copy_pexp(p), *k),
        Addr::Elem(p, i) => Addr::Elem(copy_pexp(p), copy_exp(i)),
    }
}

pub fn copy_arg(a: &Arg) -> (r: Arg)
    ensures
        r == *a,
{
    match a {
        Arg::Int(e) => Arg::Int(copy_exp(e)),
        Arg::Ptr(p) => Arg::Ptr(copy_pexp(p)),
    }
}

pub fn copy_args(a: &Args) -> (r: Args)
    ensures
        r == *a,
    decreases *a,
{
    match a {
        Args::Nil => Args::Nil,
        Args::Cons(x, rest) => Args::Cons(
            copy_arg(x),
            Box::new(copy_args(rest)),
        ),
    }
}

/// The argument list of a `Vec`, in order.
pub fn args_of(v: Vec<Arg>) -> Args {
    let mut v = v;
    let mut r = Args::Nil;
    while let Some(x) = v.pop()
        decreases v.len(),
    {
        r = Args::Cons(x, Box::new(r));
    }
    r
}

pub fn copy_stm(s: &Stm) -> (r: Stm)
    ensures
        r == *s,
    decreases *s,
{
    match s {
        Stm::Nop => Stm::Nop,
        Stm::Move(t, e) => Stm::Move(*t, copy_exp(e)),
        Stm::PMove(t, p) => Stm::PMove(*t, copy_pexp(p)),
        Stm::Store(a, v) => Stm::Store(copy_addr(a), copy_arg(v)),
        Stm::Seq(a, b) => Stm::Seq(
            Box::new(copy_stm(a)),
            Box::new(copy_stm(b)),
        ),
        Stm::If(c, a, b) => Stm::If(
            copy_exp(c),
            Box::new(copy_stm(a)),
            Box::new(copy_stm(b)),
        ),
        Stm::While(c, b) => Stm::While(copy_exp(c), Box::new(copy_stm(b))),
        Stm::Break(n) => Stm::Break(*n),
        Stm::Call(d, f, a) => Stm::Call(*d, *f, copy_args(a)),
        Stm::RtCall(d, f, a) => Stm::RtCall(*d, *f, copy_args(a)),
    }
}

fn is_int_dst(d: Option<Dst>, t: Temp) -> (r: bool)
    ensures
        r == (d == Some(Dst::Int(t))),
{
    match d {
        Some(Dst::Int(x)) => x == t,
        _ => false,
    }
}

pub fn writes_temp(s: &Stm, t: Temp) -> (r: bool)
    ensures
        r == writes(*s, t),
    decreases *s,
{
    match s {
        Stm::Move(d, _) => *d == t,
        Stm::Call(d, _, _) => is_int_dst(*d, t),
        Stm::RtCall(d, _, _) => is_int_dst(*d, t),
        Stm::Seq(a, b) => writes_temp(a, t) || writes_temp(b, t),
        Stm::If(_, a, b) => writes_temp(a, t) || writes_temp(b, t),
        Stm::While(_, b) => writes_temp(b, t),
        _ => false,
    }
}

proof fn lemma_break_depth_bound(s: Stm)
    ensures
        break_depth(s) <= u32::MAX as nat + 1,
    decreases s,
{
    match s {
        Stm::Seq(a, b) => {
            lemma_break_depth_bound(*a);
            lemma_break_depth_bound(*b);
        },
        Stm::If(_, a, b) => {
            lemma_break_depth_bound(*a);
            lemma_break_depth_bound(*b);
        },
        Stm::While(_, b) => lemma_break_depth_bound(*b),
        _ => {},
    }
}

pub fn break_depth_of(s: &Stm) -> (r: u64)
    ensures
        r == break_depth(*s),
    decreases *s,
{
    proof {
        lemma_break_depth_bound(*s);
    }
    match s {
        Stm::Break(n) => *n as u64 + 1,
        Stm::Seq(a, b) | Stm::If(_, a, b) => {
            let (x, y) = (break_depth_of(a), break_depth_of(b));
            if x >= y { x } else { y }
        },
        Stm::While(_, b) => {
            let x = break_depth_of(b);
            if x > 0 { x - 1 } else { 0 }
        },
        _ => 0,
    }
}

pub fn sort_eq(a: Sort, b: Sort) -> (r: bool)
    ensures
        r == (a == b),
{
    matches!((a, b), (Sort::Int, Sort::Int) | (Sort::Ptr, Sort::Ptr))
}

pub fn arg_sort_of(a: &Arg) -> (r: Sort)
    ensures
        r == arg_sort(*a),
{
    match a {
        Arg::Int(_) => Sort::Int,
        Arg::Ptr(_) => Sort::Ptr,
    }
}

pub fn dst_sort_of(d: Dst) -> (r: Sort)
    ensures
        r == dst_sort(d),
{
    match d {
        Dst::Int(_) => Sort::Int,
        Dst::Ptr(_) => Sort::Ptr,
    }
}

pub fn dst_fits_of(d: Option<Dst>, r: Option<Sort>) -> (b: bool)
    ensures
        b == dst_fits(d, r),
{
    match (d, r) {
        (Some(x), Some(s)) => sort_eq(dst_sort_of(x), s),
        (Some(_), None) => false,
        (None, _) => true,
    }
}

pub fn rt_params_of(f: Rt) -> (r: Vec<Sort>)
    ensures
        r@ == rt_params(f),
{
    let (i, p) = (Sort::Int, Sort::Ptr);
    let mut r = Vec::new();
    match f {
        Rt::Sys(Sys::Print) => r.push(p),
        Rt::Sys(Sys::Exit) => r.push(i),
        Rt::Sys(_) => {},
        Rt::Lib(Lib::Chr) | Rt::Lib(Lib::Not) => r.push(i),
        Rt::Lib(Lib::Substring) => {
            r.push(p);
            r.push(i);
            r.push(i);
        },
        Rt::Lib(Lib::Concat) | Rt::Lib(Lib::StringEq) => {
            r.push(p);
            r.push(p);
        },
        Rt::Lib(Lib::StringCmp) => {
            r.push(p);
            r.push(p);
        },
        Rt::Lib(_) => r.push(p),
        Rt::Alloc(Alloc::Record) => {},
        Rt::Alloc(Alloc::Array) => {
            r.push(i);
            r.push(i);
        },
        Rt::Alloc(Alloc::ArrayPtr) => {
            r.push(i);
            r.push(p);
        },
    }
    proof {
        assert(r@ =~= rt_params(f));
    }
    r
}

pub fn rt_result_of(f: Rt) -> (r: Option<Sort>)
    ensures
        r == rt_result(f),
{
    match f {
        Rt::Sys(Sys::Getchar) => Some(Sort::Ptr),
        Rt::Sys(_) => None,
        Rt::Lib(Lib::Chr) | Rt::Lib(Lib::Substring) | Rt::Lib(Lib::Concat) => {
            Some(Sort::Ptr)
        },
        Rt::Lib(_) => Some(Sort::Int),
        Rt::Alloc(_) => Some(Sort::Ptr),
    }
}

pub fn param_sorts_of(ps: &[Dst]) -> (r: Vec<Sort>)
    ensures
        r@ == param_sorts(ps@),
{
    let mut r: Vec<Sort> = Vec::new();
    let mut i: usize = 0;
    while i < ps.len()
        invariant
            i <= ps@.len(),
            r@ == param_sorts(ps@.subrange(0, i as int)),
        decreases ps@.len() - i,
    {
        r.push(dst_sort_of(ps[i]));
        proof {
            assert(param_sorts(ps@.subrange(0, i + 1)) =~= param_sorts(
                ps@.subrange(0, i as int),
            ).push(dst_sort(ps@[i as int])));
        }
        i += 1;
    }
    proof {
        assert(ps@.subrange(0, ps@.len() as int) =~= ps@);
    }
    r
}

/// The arguments `a` have the sorts `ss[i..]`.
pub fn sorts_are(a: &Args, ss: &Vec<Sort>, i: usize) -> (r: bool)
    requires
        i <= ss@.len(),
    ensures
        r == (arg_sorts(*a) == ss@.subrange(i as int, ss@.len() as int)),
    decreases *a,
{
    let ghost rest = ss@.subrange(i as int, ss@.len() as int);
    match a {
        Args::Nil => {
            proof {
                if i < ss.len() {
                    assert(rest.len() > 0);
                } else {
                    assert(rest =~= Seq::empty());
                }
            }
            i == ss.len()
        },
        Args::Cons(x, more) => {
            if i == ss.len() {
                proof {
                    assert(arg_sorts(*a).len() > 0);
                }
                return false;
            }
            let head = sort_eq(arg_sort_of(x), ss[i]);
            let tail = sorts_are(more, ss, i + 1);
            proof {
                let s = arg_sorts(*a);
                assert(rest =~= seq![ss@[i as int]] + ss@.subrange(
                    i + 1,
                    ss@.len() as int,
                ));
                // two lists are equal when their heads and tails are
                assert(s[0] == arg_sort(*x));
                assert(rest[0] == ss@[i as int]);
                assert(s.drop_first() =~= arg_sorts(**more));
                assert(rest.drop_first() =~= ss@.subrange(
                    i + 1,
                    ss@.len() as int,
                ));
                if head && tail {
                    assert(s =~= rest);
                }
            }
            head && tail
        },
    }
}

pub fn check_calls(s: &Stm, fs: &Vec<Fun>) -> (r: bool)
    ensures
        r == calls_ok(*s, fs@),
    decreases *s,
{
    match s {
        Stm::Call(d, k, a) => {
            if (*k as usize) >= fs.len() {
                return false;
            }
            let fun = &fs[*k as usize];
            let ps = param_sorts_of(&fun.params);
            proof {
                assert(ps@.subrange(0, ps@.len() as int) =~= ps@);
            }
            sorts_are(a, &ps, 0) && dst_fits_of(
                *d,
                Some(arg_sort_of(&fun.result)),
            )
        },
        Stm::RtCall(d, f, a) => {
            let args_ok = match f {
                Rt::Alloc(Alloc::Record) => true,
                _ => {
                    let ps = rt_params_of(*f);
                    proof {
                        assert(ps@.subrange(0, ps@.len() as int) =~= ps@);
                    }
                    sorts_are(a, &ps, 0)
                },
            };
            args_ok && dst_fits_of(*d, rt_result_of(*f))
        },
        Stm::Seq(a, b) | Stm::If(_, a, b) => {
            check_calls(a, fs) && check_calls(b, fs)
        },
        Stm::While(_, b) => check_calls(b, fs),
        _ => true,
    }
}

pub fn is_loop_free(s: &Stm) -> (r: bool)
    ensures
        r == loop_free(*s),
    decreases *s,
{
    match s {
        Stm::Seq(a, b) => is_loop_free(a) && is_loop_free(b),
        Stm::If(_, a, b) => is_loop_free(a) && is_loop_free(b),
        Stm::While(_, _) => false,
        _ => true,
    }
}

/// Saturation point for executable size computations.
pub const SIZE_SAT: u64 = 0x4000_0000_0000_0000;

pub open spec fn sat(n: nat) -> nat {
    if n < SIZE_SAT {
        n
    } else {
        SIZE_SAT as nat
    }
}

/// `x + y`, saturated, for `x` and `y` at most `SIZE_SAT`.
fn sat_add(x: u64, y: u64) -> (r: u64)
    requires
        x <= SIZE_SAT,
        y <= SIZE_SAT,
    ensures
        r == sat(x as nat + y as nat),
{
    let n = x + y;
    if n < SIZE_SAT { n } else { SIZE_SAT }
}

pub fn exp_size(e: &Exp) -> (r: u64)
    ensures
        r == sat(size_e(*e)),
    decreases *e,
{
    match e {
        Exp::Const(_) => 1,
        Exp::Temp(_) => 1,
        Exp::BinOp(_, a, b) => sat_add(sat_add(exp_size(a), exp_size(b)), 1),
        Exp::Load(a) => sat_add(addr_size(a), 1),
        Exp::PtrEq(p, q) => sat_add(sat_add(pexp_size(p), pexp_size(q)), 1),
    }
}

pub fn pexp_size(p: &PExp) -> (r: u64)
    ensures
        r == sat(size_p(*p)),
    decreases *p,
{
    match p {
        PExp::Load(a) => sat_add(addr_size(a), 1),
        _ => 1,
    }
}

pub fn addr_size(a: &Addr) -> (r: u64)
    ensures
        r == sat(size_a(*a)),
    decreases *a,
{
    match a {
        Addr::Field(p, _) => pexp_size(p),
        Addr::Elem(p, i) => sat_add(pexp_size(p), exp_size(i)),
    }
}

pub fn arg_size(a: &Arg) -> (r: u64)
    ensures
        r == sat(size_arg(*a)),
{
    match a {
        Arg::Int(e) => exp_size(e),
        Arg::Ptr(p) => pexp_size(p),
    }
}

pub fn args_size(a: &Args) -> (r: u64)
    ensures
        r == sat(size_args(*a)),
    decreases *a,
{
    match a {
        Args::Nil => 0,
        Args::Cons(x, rest) => sat_add(arg_size(x), args_size(rest)),
    }
}

pub fn stm_size(s: &Stm) -> (r: u64)
    ensures
        r == sat(size(*s)),
    decreases *s,
{
    match s {
        Stm::Nop => 0,
        Stm::Move(_, e) => sat_add(exp_size(e), 1),
        Stm::PMove(_, p) => sat_add(pexp_size(p), 1),
        Stm::Store(a, v) => sat_add(sat_add(addr_size(a), arg_size(v)), 1),
        Stm::Seq(a, b) => sat_add(stm_size(a), stm_size(b)),
        Stm::If(c, a, b) => sat_add(
            sat_add(sat_add(exp_size(c), stm_size(a)), stm_size(b)),
            1,
        ),
        Stm::While(c, b) => sat_add(sat_add(exp_size(c), stm_size(b)), 1),
        Stm::Break(_) => 1,
        Stm::Call(_, _, a) | Stm::RtCall(_, _, a) => sat_add(args_size(a), 1),
    }
}

} // verus!
