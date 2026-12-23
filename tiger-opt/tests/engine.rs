// SPDX-License-Identifier: LicenseRef-MITNC-1.0

//! Executable checks of the optimiser, against an independent interpreter
//! that follows `src/sem.rs`.  They check the specification, not the proofs.

use std::cell::Cell;
use std::collections::HashMap;
use tiger_opt::ir::{
    args_of, copy_arg, copy_exp, copy_stm, Addr, Alloc, Arg, Args, BinOp, Dst,
    Exp, Fun, Lib, PExp, Prog, Rt, Stm, Sys,
};
use tiger_opt::pipeline::{optimize, run_pipeline, Pass};
use tiger_opt::prog::optimize_prog;
use tiger_opt::sem::{Fault, Mode, Overflow, Width};
use tiger_opt::tiger::{mk_for, mk_ge, mk_gt, mk_ptr_ne, mk_while_pre};
use tiger_opt::wf::check_prog;

// ----- reference interpreter (mirrors src/sem.rs) --------------------------

#[derive(Clone, Copy, Debug, PartialEq)]
enum Ptr {
    Null,
    Ref(usize),
}

#[derive(Clone, Debug, PartialEq)]
enum Val {
    Int(i128),
    Ptr(Ptr),
}

#[derive(Clone, Debug, PartialEq)]
enum Obj {
    /// The fields of a record or the elements of an array.
    Words(Vec<Val>),
    /// A string.
    Bytes(Vec<u8>),
}

#[derive(Clone, Debug, PartialEq)]
enum Event {
    Out(Vec<u8>),
    Flush,
    In(Option<u8>),
}

/// The events so far, and the input not yet read.
#[derive(Clone, Debug, PartialEq, Default)]
struct World {
    events: Vec<Event>,
    input: Vec<u8>,
}

#[derive(Clone, Debug, PartialEq, Default)]
struct Env {
    temps: HashMap<u32, i64>,
    ptrs: HashMap<u32, Ptr>,
    blocks: HashMap<usize, Obj>,
    /// The next block to allocate.
    next: usize,
    world: World,
}

/// Every outcome keeps the world, as in `src/sem.rs`.
#[derive(Clone, Debug, PartialEq)]
enum Outcome {
    Done(Env),
    Break(u32, Env),
    Fault(&'static str, World),
    Exit(i128, World),
    Timeout(World),
}

fn events(o: &Outcome) -> &[Event] {
    match o {
        Outcome::Done(e) | Outcome::Break(_, e) => &e.world.events,
        Outcome::Fault(_, w) | Outcome::Exit(_, w) | Outcome::Timeout(w) => {
            &w.events
        }
    }
}

/// A world with these events and no input left.
fn saw(events: Vec<Event>) -> World {
    World {
        events,
        input: vec![],
    }
}

/// `b` gets at least as far as `a` (`approx` in `src/sem.rs`).
fn approx(a: &Outcome, b: &Outcome) -> bool {
    match a {
        Outcome::Timeout(w) => events(b).starts_with(&w.events),
        _ => a == b,
    }
}

fn fault_name(f: Fault) -> &'static str {
    match f {
        Fault::DivByZero => "div0",
        Fault::Overflow => "overflow",
        Fault::Nil => "nil",
        Fault::Bounds => "bounds",
        Fault::ChrRange => "chr",
        Fault::SubstringRange => "substring",
        Fault::NegativeSize => "negative size",
    }
}

fn bits(m: Mode) -> u32 {
    match m.width {
        Width::W32 => 32,
        Width::W64 => 64,
    }
}

/// Truncate to the target width (two's complement).
fn wrap(v: i128, m: Mode) -> i128 {
    let b = bits(m);
    let modulus = 1i128 << b;
    let min = -(modulus / 2);
    (v - min).rem_euclid(modulus) + min
}

fn finish(v: i128, m: Mode) -> Result<i128, Fault> {
    if wrap(v, m) == v {
        Ok(v)
    } else {
        match m.overflow {
            Overflow::Wrap => Ok(wrap(v, m)),
            Overflow::Trap => Err(Fault::Overflow),
        }
    }
}

/// A place: word `i` of block `b`.
#[derive(Clone, Copy, Debug)]
struct Loc(usize, usize);

fn words_len(env: &Env, b: usize) -> i128 {
    match env.blocks.get(&b) {
        Some(Obj::Words(ws)) => ws.len() as i128,
        _ => 0,
    }
}

/// What a place holds; nothing past the end of the words.
fn read_loc(env: &Env, Loc(b, i): Loc) -> Option<Val> {
    match env.blocks.get(&b) {
        Some(Obj::Words(ws)) => ws.get(i).cloned(),
        _ => None,
    }
}

fn write_loc(env: &mut Env, Loc(b, i): Loc, v: Val) {
    if let Some(Obj::Words(ws)) = env.blocks.get_mut(&b)
        && let Some(slot) = ws.get_mut(i)
    {
        *slot = v;
    }
}

/// A value of the wrong sort, or none, reads as `0` or `nil`.
fn as_int(v: Option<Val>) -> i128 {
    match v {
        Some(Val::Int(x)) => x,
        _ => 0,
    }
}

fn as_ptr(v: Option<Val>) -> Ptr {
    match v {
        Some(Val::Ptr(p)) => p,
        _ => Ptr::Null,
    }
}

fn eval(e: &Exp, env: &Env, m: Mode) -> Result<i128, Fault> {
    match e {
        Exp::Const(c) => Ok(wrap(*c as i128, m)),
        Exp::Temp(t) => Ok(wrap(*env.temps.get(t).unwrap_or(&0) as i128, m)),
        Exp::BinOp(op, a, b) => {
            let x = eval(a, env, m)?;
            let y = eval(b, env, m)?;
            match op {
                BinOp::Add => finish(x + y, m),
                BinOp::Sub => finish(x - y, m),
                BinOp::Mul => finish(x * y, m),
                // i128 `/` truncates towards zero, like `trunc_div`.
                BinOp::Div if y == 0 => Err(Fault::DivByZero),
                BinOp::Div => finish(x / y, m),
                BinOp::Lt => Ok((x < y) as i128),
                BinOp::Le => Ok((x <= y) as i128),
                BinOp::Eq => Ok((x == y) as i128),
                BinOp::Ne => Ok((x != y) as i128),
            }
        }
        Exp::Load(a) => {
            let l = eval_addr(a, env, m)?;
            Ok(wrap(as_int(read_loc(env, l)), m))
        }
        Exp::PtrEq(p, q) => {
            let x = peval(p, env, m)?;
            let y = peval(q, env, m)?;
            Ok((x == y) as i128)
        }
    }
}

fn peval(p: &PExp, env: &Env, m: Mode) -> Result<Ptr, Fault> {
    match p {
        PExp::Nil => Ok(Ptr::Null),
        PExp::Temp(t) => Ok(*env.ptrs.get(t).unwrap_or(&Ptr::Null)),
        // the literals are the first blocks
        PExp::Str(k) => Ok(Ptr::Ref(*k as usize)),
        PExp::Load(a) => Ok(as_ptr(read_loc(env, eval_addr(a, env, m)?))),
    }
}

/// The pointer, then the index; then `nil` and the bounds.
fn eval_addr(a: &Addr, env: &Env, m: Mode) -> Result<Loc, Fault> {
    match a {
        Addr::Field(p, k) => match peval(p, env, m)? {
            Ptr::Null => Err(Fault::Nil),
            Ptr::Ref(b) => Ok(Loc(b, *k as usize)),
        },
        Addr::Elem(p, i) => {
            let x = peval(p, env, m)?;
            let v = eval(i, env, m)?;
            match x {
                Ptr::Null => Err(Fault::Nil),
                Ptr::Ref(b) if 0 <= v && v < words_len(env, b) => {
                    Ok(Loc(b, v as usize))
                }
                Ptr::Ref(_) => Err(Fault::Bounds),
            }
        }
    }
}

fn eval_arg(a: &Arg, env: &Env, m: Mode) -> Result<Val, Fault> {
    Ok(match a {
        Arg::Int(e) => Val::Int(eval(e, env, m)?),
        Arg::Ptr(p) => Val::Ptr(peval(p, env, m)?),
    })
}

fn eval_args(a: &Args, env: &Env, m: Mode) -> Result<Vec<Val>, Fault> {
    let mut vs = Vec::new();
    let mut a = a;
    while let Args::Cons(x, rest) = a {
        vs.push(eval_arg(x, env, m)?);
        a = rest;
    }
    Ok(vs)
}

fn assign(env: &mut Env, d: Dst, v: Val) {
    match d {
        Dst::Int(t) => {
            env.temps.insert(t, as_int(Some(v)) as i64);
        }
        Dst::Ptr(t) => {
            env.ptrs.insert(t, as_ptr(Some(v)));
        }
    }
}

fn give(env: &mut Env, d: Option<Dst>, r: Option<Val>) {
    if let (Some(d), Some(v)) = (d, r) {
        assign(env, d, v);
    }
}

/// How a runtime call ends.
enum RtEnd {
    Ret(Option<Val>),
    Fault(Fault),
    Exit(i128),
}

fn str_of(env: &Env, p: Ptr) -> Vec<u8> {
    match p {
        Ptr::Ref(b) => match env.blocks.get(&b) {
            Some(Obj::Bytes(s)) => s.clone(),
            _ => vec![],
        },
        Ptr::Null => vec![],
    }
}

/// A pointer to a new block holding `o`.
fn new_block(env: &mut Env, o: Obj) -> Option<Val> {
    let b = env.next;
    env.blocks.insert(b, o);
    env.next += 1;
    Some(Val::Ptr(Ptr::Ref(b)))
}

/// The runtime library on the arguments `vs`.  An argument that is missing
/// reads as `0` or `nil`.
fn rt_call(f: Rt, vs: &[Val], env: &mut Env, m: Mode) -> RtEnd {
    let int = |k: usize| as_int(vs.get(k).cloned());
    let ptr = |k: usize| as_ptr(vs.get(k).cloned());
    let (s0, s1) = (str_of(env, ptr(0)), str_of(env, ptr(1)));
    let (i0, i1, i2) = (int(0), int(1), int(2));
    let ret_int = |v: i128| RtEnd::Ret(Some(Val::Int(v)));
    match f {
        Rt::Sys(Sys::Print) => {
            env.world.events.push(Event::Out(s0));
            RtEnd::Ret(None)
        }
        Rt::Sys(Sys::Flush) => {
            env.world.events.push(Event::Flush);
            RtEnd::Ret(None)
        }
        Rt::Sys(Sys::Getchar) => {
            if env.world.input.is_empty() {
                env.world.events.push(Event::In(None));
                RtEnd::Ret(new_block(env, Obj::Bytes(vec![])))
            } else {
                let c = env.world.input.remove(0);
                env.world.events.push(Event::In(Some(c)));
                RtEnd::Ret(new_block(env, Obj::Bytes(vec![c])))
            }
        }
        Rt::Sys(Sys::Exit) => RtEnd::Exit(i0),
        Rt::Lib(Lib::Ord) => ret_int(s0.first().map_or(-1, |c| *c as i128)),
        Rt::Lib(Lib::Chr) if (0..=255).contains(&i0) => {
            RtEnd::Ret(new_block(env, Obj::Bytes(vec![i0 as u8])))
        }
        Rt::Lib(Lib::Chr) => RtEnd::Fault(Fault::ChrRange),
        Rt::Lib(Lib::Size) => ret_int(wrap(s0.len() as i128, m)),
        Rt::Lib(Lib::Substring)
            if i1 >= 0 && i2 >= 0 && i1 + i2 <= s0.len() as i128 =>
        {
            let s = s0[i1 as usize..(i1 + i2) as usize].to_vec();
            RtEnd::Ret(new_block(env, Obj::Bytes(s)))
        }
        Rt::Lib(Lib::Substring) => RtEnd::Fault(Fault::SubstringRange),
        Rt::Lib(Lib::Concat) => {
            RtEnd::Ret(new_block(env, Obj::Bytes([s0, s1].concat())))
        }
        Rt::Lib(Lib::Not) => ret_int((i0 == 0) as i128),
        Rt::Lib(Lib::StringEq) => ret_int((s0 == s1) as i128),
        // `Vec<u8>` orders lexicographically, by unsigned bytes, with a
        // proper prefix first
        Rt::Lib(Lib::StringCmp) => ret_int(s0.cmp(&s1) as i128),
        // a record holds its values as they are
        Rt::Alloc(Alloc::Record) => {
            RtEnd::Ret(new_block(env, Obj::Words(vs.to_vec())))
        }
        Rt::Alloc(_) if i0 < 0 => RtEnd::Fault(Fault::NegativeSize),
        Rt::Alloc(Alloc::Array) => {
            let es = vec![Val::Int(i1); i0 as usize];
            RtEnd::Ret(new_block(env, Obj::Words(es)))
        }
        Rt::Alloc(Alloc::ArrayPtr) => {
            let es = vec![Val::Ptr(ptr(1)); i0 as usize];
            RtEnd::Ret(new_block(env, Obj::Words(es)))
        }
    }
}

thread_local! {
    /// Calls run so far, to check that the random tests exercise them.
    static CALLS: Cell<u64> = const { Cell::new(0) };
}

/// A statement without calls.
fn exec(s: &Stm, env: Env, fuel: u64, mode: Mode) -> Outcome {
    run(s, env, fuel, mode, &[])
}

fn fault(f: Fault, env: &Env) -> Outcome {
    Outcome::Fault(fault_name(f), env.world.clone())
}

/// A statement against a table of functions.
fn run(s: &Stm, env: Env, fuel: u64, mode: Mode, funs: &[Fun]) -> Outcome {
    match s {
        Stm::Nop => Outcome::Done(env),
        Stm::Break(n) => Outcome::Break(*n, env),
        Stm::Move(t, e) => match eval(e, &env, mode) {
            Ok(v) => {
                let mut env = env;
                env.temps.insert(*t, v as i64);
                Outcome::Done(env)
            }
            Err(f) => fault(f, &env),
        },
        Stm::PMove(t, p) => match peval(p, &env, mode) {
            Ok(x) => {
                let mut env = env;
                env.ptrs.insert(*t, x);
                Outcome::Done(env)
            }
            Err(f) => fault(f, &env),
        },
        // the place first, then the value
        Stm::Store(a, v) => {
            let place = eval_addr(a, &env, mode);
            match place.and_then(|l| Ok((l, eval_arg(v, &env, mode)?))) {
                Ok((l, x)) => {
                    let mut env = env;
                    write_loc(&mut env, l, x);
                    Outcome::Done(env)
                }
                Err(f) => fault(f, &env),
            }
        }
        Stm::Seq(a, b) => match run(a, env, fuel, mode, funs) {
            Outcome::Done(env) => run(b, env, fuel, mode, funs),
            o => o,
        },
        Stm::If(c, a, b) => match eval(c, &env, mode) {
            Ok(0) => run(b, env, fuel, mode, funs),
            Ok(_) => run(a, env, fuel, mode, funs),
            Err(f) => fault(f, &env),
        },
        Stm::While(c, b) => match eval(c, &env, mode) {
            Ok(0) => Outcome::Done(env),
            Ok(_) if fuel == 0 => Outcome::Timeout(env.world),
            Ok(_) => match run(b, env, fuel - 1, mode, funs) {
                Outcome::Done(env) => run(s, env, fuel - 1, mode, funs),
                Outcome::Break(0, env) => Outcome::Done(env),
                Outcome::Break(n, env) => Outcome::Break(n - 1, env),
                o => o,
            },
            Err(f) => fault(f, &env),
        },
        // the callee starts with only its parameters set and shares memory;
        // a call uses one unit of fuel, and a missing function never returns
        Stm::Call(d, k, a) => match eval_args(a, &env, mode) {
            Err(f) => fault(f, &env),
            Ok(vs) => {
                let Some(fun) = funs.get(*k as usize) else {
                    return Outcome::Timeout(env.world);
                };
                if fuel == 0 {
                    return Outcome::Timeout(env.world);
                }
                CALLS.with(|c| c.set(c.get() + 1));
                let mut callee = Env {
                    blocks: env.blocks.clone(),
                    next: env.next,
                    world: env.world.clone(),
                    ..Env::default()
                };
                for (p, v) in fun.params.iter().zip(vs) {
                    assign(&mut callee, *p, v);
                }
                let end = match run(&fun.body, callee, fuel - 1, mode, funs) {
                    Outcome::Done(e) | Outcome::Break(_, e) => e,
                    o => return o,
                };
                match eval_arg(&fun.result, &end, mode) {
                    Err(f) => fault(f, &end),
                    Ok(v) => {
                        let mut back = Env {
                            temps: env.temps,
                            ptrs: env.ptrs,
                            blocks: end.blocks,
                            next: end.next,
                            world: end.world,
                        };
                        give(&mut back, *d, Some(v));
                        Outcome::Done(back)
                    }
                }
            }
        },
        // the runtime library: no fuel
        Stm::RtCall(d, f, a) => match eval_args(a, &env, mode) {
            Err(e) => fault(e, &env),
            Ok(vs) => {
                let mut env = env;
                match rt_call(*f, &vs, &mut env, mode) {
                    RtEnd::Ret(r) => {
                        give(&mut env, *d, r);
                        Outcome::Done(env)
                    }
                    RtEnd::Fault(e) => fault(e, &env),
                    RtEnd::Exit(c) => Outcome::Exit(c, env.world),
                }
            }
        },
    }
}

/// The state a program starts in (`prog::init_env`): literal `k` in block
/// `k`.
fn init(p: &Prog, input: &[u8]) -> Env {
    let mut env = Env::default();
    for (k, s) in p.strs.iter().enumerate() {
        env.blocks.insert(k, Obj::Bytes(s.clone()));
    }
    env.next = p.strs.len();
    env.world.input = input.to_vec();
    env
}

fn size_e(e: &Exp) -> u64 {
    match e {
        Exp::Const(_) | Exp::Temp(_) => 1,
        Exp::BinOp(_, a, b) => 1 + size_e(a) + size_e(b),
        Exp::Load(a) => 1 + size_a(a),
        Exp::PtrEq(p, q) => 1 + size_p(p) + size_p(q),
    }
}

fn size_p(p: &PExp) -> u64 {
    match p {
        PExp::Load(a) => 1 + size_a(a),
        _ => 1,
    }
}

fn size_a(a: &Addr) -> u64 {
    match a {
        Addr::Field(p, _) => size_p(p),
        Addr::Elem(p, i) => size_p(p) + size_e(i),
    }
}

fn size_arg(a: &Arg) -> u64 {
    match a {
        Arg::Int(e) => size_e(e),
        Arg::Ptr(p) => size_p(p),
    }
}

fn size(s: &Stm) -> u64 {
    match s {
        Stm::Nop => 0,
        Stm::Move(_, e) => 1 + size_e(e),
        Stm::PMove(_, p) => 1 + size_p(p),
        Stm::Store(a, v) => 1 + size_a(a) + size_arg(v),
        Stm::Seq(a, b) => size(a) + size(b),
        Stm::If(c, a, b) => 1 + size_e(c) + size(a) + size(b),
        Stm::While(c, b) => 1 + size_e(c) + size(b),
        Stm::Break(_) => 1,
        Stm::Call(_, _, a) | Stm::RtCall(_, _, a) => {
            let mut n = 1;
            let mut a = a;
            while let Args::Cons(x, rest) = a {
                n += size_arg(x);
                a = rest;
            }
            n
        }
    }
}

// ----- constructors --------------------------------------------------------

fn c(v: i64) -> Exp {
    Exp::Const(v)
}
fn t(n: u32) -> Exp {
    Exp::Temp(n)
}
fn bin(op: BinOp, a: Exp, b: Exp) -> Exp {
    Exp::BinOp(op, Box::new(a), Box::new(b))
}
fn mv(n: u32, e: Exp) -> Stm {
    Stm::Move(n, e)
}
fn seq(a: Stm, b: Stm) -> Stm {
    Stm::Seq(Box::new(a), Box::new(b))
}
fn while_(c: Exp, b: Stm) -> Stm {
    Stm::While(c, Box::new(b))
}
fn if_(c: Exp, a: Stm, b: Stm) -> Stm {
    Stm::If(c, Box::new(a), Box::new(b))
}
fn pt(n: u32) -> PExp {
    PExp::Temp(n)
}
fn field(p: PExp, k: u32) -> Addr {
    Addr::Field(p, k)
}
fn elem(p: PExp, i: Exp) -> Addr {
    Addr::Elem(p, i)
}
fn load(a: Addr) -> Exp {
    Exp::Load(Box::new(a))
}
fn pload(a: Addr) -> PExp {
    PExp::Load(Box::new(a))
}
fn ptr_eq(p: PExp, q: PExp) -> Exp {
    Exp::PtrEq(Box::new(p), Box::new(q))
}
fn int(e: Exp) -> Arg {
    Arg::Int(e)
}
fn ptr(p: PExp) -> Arg {
    Arg::Ptr(p)
}
fn ints(es: Vec<Exp>) -> Vec<Arg> {
    es.into_iter().map(Arg::Int).collect()
}
fn rt(d: Option<Dst>, f: Rt, a: Vec<Arg>) -> Stm {
    Stm::RtCall(d, f, args_of(a))
}
/// The statements in order.
fn block(ss: Vec<Stm>) -> Stm {
    ss.into_iter().reduce(seq).unwrap_or(Stm::Nop)
}

fn simplify(e: Exp, mode: Mode) -> String {
    // through `optimize`, as a `Move` to temporary 0
    let r = optimize(&[Pass::Simplify], mv(0, e), mode);
    match r {
        Stm::Move(_, e) => format!("{e:?}"),
        other => panic!("unexpected {other:?}"),
    }
}

// ----- rules ---------------------------------------------------------------

const MODES: [Mode; 4] = [
    Mode {
        width: Width::W64,
        overflow: Overflow::Wrap,
    },
    Mode {
        width: Width::W64,
        overflow: Overflow::Trap,
    },
    Mode {
        width: Width::W32,
        overflow: Overflow::Wrap,
    },
    Mode {
        width: Width::W32,
        overflow: Overflow::Trap,
    },
];
const WRAP64: Mode = MODES[0];
const TRAP64: Mode = MODES[1];
const WRAP32: Mode = MODES[2];

fn show(e: &Exp) -> String {
    format!("{e:?}")
}

#[test]
fn constant_folding() {
    use BinOp::*;
    let e = bin(Add, bin(Mul, c(6), c(7)), bin(Div, c(-7), c(2)));
    assert_eq!(simplify(e, WRAP64), "Const(39)");
    // faulting or out-of-range results are left alone
    assert_eq!(
        simplify(bin(Div, c(1), c(0)), WRAP64),
        show(&bin(Div, c(1), c(0)))
    );
    let ovf = || bin(Add, c(i64::MAX), c(1));
    assert_eq!(simplify(ovf(), WRAP64), show(&ovf()));
    // folding respects the target width
    let ovf32 = || bin(Add, c(i32::MAX as i64), c(1));
    assert_eq!(simplify(ovf32(), WRAP32), show(&ovf32()));
    assert_eq!(simplify(ovf32(), WRAP64), "Const(2147483648)");
}

#[test]
fn literals_are_truncated_to_the_target_width() {
    let env = Env::default();
    assert_eq!(eval(&c(1 << 32), &env, WRAP32).map_err(fault_name), Ok(0));
    assert_eq!(
        eval(&c(1 << 32), &env, WRAP64).map_err(fault_name),
        Ok(1 << 32)
    );
    // so `if 2^32` is not folded to its then-branch on a 32-bit target
    let prog = || if_(c(1 << 32), mv(0, c(1)), mv(0, c(2)));
    let out = optimize(&[Pass::FoldBranches], prog(), WRAP32);
    assert_eq!(format!("{out:?}"), format!("{:?}", prog()));
    let out = optimize(&[Pass::FoldBranches], prog(), WRAP64);
    assert_eq!(format!("{out:?}"), format!("{:?}", mv(0, c(1))));
}

#[test]
fn identities() {
    use BinOp::*;
    for mode in MODES {
        assert_eq!(simplify(bin(Add, t(1), c(0)), mode), "Temp(1)");
        assert_eq!(simplify(bin(Mul, c(1), t(1)), mode), "Temp(1)");
        assert_eq!(simplify(bin(Div, t(1), c(1)), mode), "Temp(1)");
        assert_eq!(simplify(bin(Mul, t(1), c(0)), mode), "Const(0)");
        assert_eq!(simplify(bin(Sub, t(1), t(1)), mode), "Const(0)");
        assert_eq!(simplify(bin(Le, t(1), t(1)), mode), "Const(1)");
        // inside an index too
        let idx = |i: Exp| load(elem(pt(0), i));
        let e = idx(bin(Add, t(1), c(0)));
        assert_eq!(simplify(e, mode), show(&idx(t(1))));
    }
}

#[test]
fn faults_are_not_dropped() {
    use BinOp::*;
    for mode in MODES {
        // `x / y` may divide by zero, so `(x / y) * 0` is not `0`
        let e = || bin(Mul, bin(Div, t(1), t(2)), c(0));
        assert_eq!(simplify(e(), mode), show(&e()));
        let e = || bin(Sub, bin(Div, t(1), t(2)), bin(Div, t(1), t(2)));
        assert_eq!(simplify(e(), mode), show(&e()));
        // a load may meet `nil` or an index outside the array
        let e = || bin(Mul, load(elem(pt(0), t(1))), c(0));
        assert_eq!(simplify(e(), mode), show(&e()));
        let f = || load(field(pt(0), 0));
        let e = || bin(Sub, f(), f());
        assert_eq!(simplify(e(), mode), show(&e()));
        // comparing pointers cannot fault
        let e = bin(Mul, ptr_eq(pt(0), PExp::Nil), c(0));
        assert_eq!(simplify(e, mode), "Const(0)");
    }
    // with trapping overflow, `x + 1` may fault too
    let e = || bin(Mul, bin(Add, t(1), c(1)), c(0));
    assert_eq!(simplify(e(), TRAP64), show(&e()));
    assert_eq!(simplify(e(), WRAP64), "Const(0)");
}

#[test]
fn reassociation_only_when_overflow_wraps() {
    use BinOp::*;
    // (x + 3) + 4  ->  x + 7
    let e = || bin(Add, bin(Add, t(1), c(3)), c(4));
    assert_eq!(simplify(e(), WRAP64), show(&bin(Add, t(1), c(7))));
    assert_eq!(simplify(e(), TRAP64), show(&e()));
    // ... because with trapping it could remove a fault:
    let env = Env {
        temps: HashMap::from([(1, i64::MAX)]),
        ..Env::default()
    };
    let e = bin(Add, bin(Add, t(1), c(1)), c(-1));
    assert_eq!(eval(&e, &env, TRAP64).map_err(fault_name), Err("overflow"));
    let e = bin(Add, t(1), c(0));
    let max = i64::MAX as i128;
    assert_eq!(eval(&e, &env, TRAP64).map_err(fault_name), Ok(max));
}

#[test]
fn unrolling_bounds_growth() {
    use BinOp::*;
    // i := 0; while i < 10 do (s := s + i; i := i + 1)
    let body = seq(mv(1, bin(Add, t(1), t(0))), mv(0, bin(Add, t(0), c(1))));
    let lp = while_(bin(Lt, t(0), c(10)), body);
    let prog = seq(mv(0, c(0)), lp);
    let n = size(&prog);
    let out = optimize(&[Pass::Unroll { max_body: 100 }], prog, WRAP64);
    assert!(size(&out) <= 2 * n);
    // too big a body: left alone
    let body = seq(mv(1, bin(Add, t(1), t(0))), mv(0, bin(Add, t(0), c(1))));
    let lp = while_(bin(Lt, t(0), c(10)), body);
    let n = size(&lp);
    let out = optimize(&[Pass::Unroll { max_body: 3 }], lp, WRAP64);
    assert_eq!(size(&out), n);
}

#[test]
fn break_leaves_the_given_number_of_loops() {
    use BinOp::*;
    let break_if = |e: Exp, n: u32| if_(e, Stm::Break(n), Stm::Nop);
    // i := 0;
    // while 1 do (j := 0;
    //             while 1 do (if j == 2 then Break(n); j := j + 1);
    //             if i == 3 then Break(0); i := i + 1)
    let prog = |n: u32| {
        let inner = while_(
            c(1),
            seq(
                break_if(bin(Eq, t(1), c(2)), n),
                mv(1, bin(Add, t(1), c(1))),
            ),
        );
        let rest = seq(
            break_if(bin(Eq, t(0), c(3)), 0),
            mv(0, bin(Add, t(0), c(1))),
        );
        seq(
            mv(0, c(0)),
            while_(c(1), seq(mv(1, c(0)), seq(inner, rest))),
        )
    };
    let end = |i: i64| Env {
        temps: HashMap::from([(0, i), (1, 2)]),
        ..Env::default()
    };
    // `Break(0)` leaves the inner loop only, `Break(1)` both
    for (n, i) in [(0, 3), (1, 0)] {
        assert_eq!(
            exec(&prog(n), Env::default(), 64, WRAP64),
            Outcome::Done(end(i))
        );
        // a `break` in either copy of an unrolled body leaves the same loops
        for max_body in [0, 100] {
            let out = optimize(&[Pass::Unroll { max_body }], prog(n), WRAP64);
            assert_eq!(
                exec(&out, Env::default(), 64, WRAP64),
                Outcome::Done(end(i))
            );
        }
    }
    // a `break` with loops left to leave is an outcome of its own, and it
    // skips the rest
    let lone = seq(while_(c(1), Stm::Break(1)), mv(0, c(1)));
    assert_eq!(
        exec(&lone, Env::default(), 1, WRAP64),
        Outcome::Break(0, Env::default())
    );
}

// ----- from the Tiger AST (`src/tiger.rs`) ----------------------------------

#[test]
fn comparisons_keep_the_operand_order() {
    let vals = [i64::MIN, -1, 0, 1, i64::MAX];
    let env = Env::default();
    for mode in MODES {
        for x in vals {
            for y in vals {
                let (xv, yv) = (
                    eval(&c(x), &env, mode).unwrap(),
                    eval(&c(y), &env, mode).unwrap(),
                );
                let gt = eval(&mk_gt(c(x), c(y)), &env, mode);
                let ge = eval(&mk_ge(c(x), c(y)), &env, mode);
                assert_eq!(gt.map_err(fault_name), Ok((xv > yv) as i128));
                assert_eq!(ge.map_err(fault_name), Ok((xv >= yv) as i128));
            }
        }
    }
    // the left operand's fault comes first; swapping would report the right
    // one's
    use BinOp::*;
    let div0 = || bin(Div, c(1), c(0));
    let ovf = || bin(Mul, c(i64::MIN), c(2));
    assert_eq!(
        eval(&mk_gt(div0(), ovf()), &env, TRAP64).map_err(fault_name),
        Err("div0")
    );
    assert_eq!(
        eval(&bin(Lt, ovf(), div0()), &env, TRAP64).map_err(fault_name),
        Err("overflow")
    );
}

/// `n := 0; for i := lo to hi do (n := n + 1; last := i)`, with `i` in 0,
/// the bound in 1, `n` in 2 and `last` in 3.
fn counting_for(lo: Exp, hi: Exp) -> Stm {
    use BinOp::*;
    let body = seq(mv(2, bin(Add, t(2), c(1))), mv(3, t(0)));
    seq(mv(2, c(0)), mk_for(0, 1, lo, hi, body))
}

/// An environment whose pointer temporary `k` points to the `k`-th of
/// `blocks`, which are blocks `0`, `1`, ...
fn heap(blocks: Vec<Obj>) -> Env {
    let mut env = Env::default();
    for (b, o) in blocks.into_iter().enumerate() {
        env.blocks.insert(b, o);
        env.ptrs.insert(b as u32, Ptr::Ref(b));
    }
    env.next = env.blocks.len();
    env
}

fn ints_of(vs: &[i128]) -> Vec<Val> {
    vs.iter().map(|v| Val::Int(*v)).collect()
}

#[test]
fn for_loops_run_from_lo_to_hi() {
    use BinOp::*;
    for mode in MODES {
        let (min, max) = match mode.width {
            Width::W32 => (i32::MIN as i64, i32::MAX as i64),
            Width::W64 => (i64::MIN, i64::MAX),
        };
        for (lo, hi) in
            [(1, 5), (3, 3), (-2, 1), (max - 2, max), (min, min + 2)]
        {
            let out =
                exec(&counting_for(c(lo), c(hi)), Env::default(), 64, mode);
            let Outcome::Done(env) = out else {
                panic!("{mode:?} {lo}..{hi}: {out:?}")
            };
            assert_eq!(env.temps[&2], hi - lo + 1, "{mode:?} {lo}..{hi}");
            assert_eq!(env.temps[&3], hi, "{mode:?} {lo}..{hi}");
        }
        // an empty range runs no iteration
        let out = exec(&counting_for(c(5), c(1)), Env::default(), 64, mode);
        let Outcome::Done(env) = out else {
            panic!("{out:?}")
        };
        assert_eq!(env.temps[&2], 0);
        // `while i <= hi do (body; i := i + 1)` would be wrong at `hi = MAX`:
        // it overflows under `Trap`, and wraps around forever under `Wrap`
        let step =
            seq(mv(2, bin(Add, t(2), c(1))), mv(0, bin(Add, t(0), c(1))));
        let naive = seq(mv(0, c(max - 1)), while_(bin(Le, t(0), c(max)), step));
        let expect = match mode.overflow {
            Overflow::Trap => Outcome::Fault("overflow", World::default()),
            Overflow::Wrap => Outcome::Timeout(World::default()),
        };
        assert_eq!(exec(&naive, Env::default(), 64, mode), expect);
    }
    // the bounds are evaluated once, left to right: `hi` reads field 0 of
    // a record, which the body changes
    let f0 = || field(pt(0), 0);
    let body = Stm::Store(f0(), int(bin(Add, load(f0()), c(1))));
    let prog = mk_for(0, 1, c(1), load(f0()), body);
    let out = exec(&prog, heap(vec![Obj::Words(ints_of(&[3]))]), 64, WRAP64);
    let Outcome::Done(end) = out else {
        panic!("{out:?}")
    };
    assert_eq!(end.blocks[&0], Obj::Words(ints_of(&[6])));
    let div0 = || bin(Div, c(1), c(0));
    let ovf = || bin(Mul, c(i64::MIN), c(2));
    let prog = mk_for(0, 1, div0(), ovf(), Stm::Nop);
    let out = exec(&prog, Env::default(), 64, TRAP64);
    assert_eq!(out, Outcome::Fault("div0", World::default()));
    // `Break(0)` in the body ends the `for`
    let body = seq(
        if_(bin(Eq, t(0), c(4)), Stm::Break(0), Stm::Nop),
        mv(2, bin(Add, t(2), c(1))),
    );
    let out =
        exec(&mk_for(0, 1, c(1), c(10), body), Env::default(), 64, WRAP64);
    let Outcome::Done(env) = out else {
        panic!("{out:?}")
    };
    assert_eq!(env.temps[&2], 3);
}

#[test]
fn a_break_in_a_while_condition_leaves_the_enclosing_loop() {
    use BinOp::*;
    // i := 0; while i < 10 do (i := i + 1;
    //   while (if i == 3 then break; 0) do ())
    // The `break` belongs to the outer loop, so lowering makes it `Break(1)`.
    let prog = |n: u32| {
        let pre = if_(bin(Eq, t(0), c(3)), Stm::Break(n), Stm::Nop);
        let inner = mk_while_pre(pre, c(0), Stm::Nop);
        seq(
            mv(0, c(0)),
            while_(
                bin(Lt, t(0), c(10)),
                seq(mv(0, bin(Add, t(0), c(1))), inner),
            ),
        )
    };
    let ends_with = |n: u32, i: i64| {
        let end = Env {
            temps: HashMap::from([(0, i)]),
            ..Env::default()
        };
        assert_eq!(
            exec(&prog(n), Env::default(), 64, WRAP64),
            Outcome::Done(end)
        );
    };
    ends_with(1, 3);
    // as `Break(0)` it would only end the inner loop
    ends_with(0, 10);
    // without statements in the condition, `While` runs the same way
    let body = || mv(1, bin(Sub, t(1), c(1)));
    let env = Env {
        temps: HashMap::from([(1, 4)]),
        ..Env::default()
    };
    let plain = exec(
        &while_(bin(Lt, c(0), t(1)), body()),
        env.clone(),
        64,
        WRAP64,
    );
    let pre = exec(
        &mk_while_pre(Stm::Nop, bin(Lt, c(0), t(1)), body()),
        env,
        64,
        WRAP64,
    );
    assert_eq!(plain, pre);
}

// ----- memory and the runtime library -----------------------------------

#[test]
fn nil_and_bounds_are_faults() {
    use BinOp::*;
    // p0 points to a record (5, 6), p1 to an array [1, 2, 3]
    let rec = Obj::Words(ints_of(&[5, 6]));
    let env = heap(vec![rec, Obj::Words(ints_of(&[1, 2, 3]))]);
    let get = |e: Exp| eval(&e, &env, WRAP64).map_err(fault_name);
    assert_eq!(get(load(field(pt(0), 1))), Ok(6));
    assert_eq!(get(load(elem(pt(1), c(2)))), Ok(3));
    assert_eq!(get(load(field(PExp::Nil, 0))), Err("nil"));
    assert_eq!(get(load(elem(PExp::Nil, c(0)))), Err("nil"));
    assert_eq!(get(load(elem(pt(1), c(3)))), Err("bounds"));
    assert_eq!(get(load(elem(pt(1), c(-1)))), Err("bounds"));
    // an unset pointer temporary is `nil`
    assert_eq!(get(load(field(pt(7), 0))), Err("nil"));
    // the pointer and the index are evaluated before the checks
    assert_eq!(
        get(load(elem(PExp::Nil, bin(Div, c(1), c(0))))),
        Err("div0")
    );
    // a store finds its place before it evaluates the value
    let s = Stm::Store(elem(pt(1), c(3)), int(bin(Div, c(1), c(0))));
    let out = exec(&s, env.clone(), 0, WRAP64);
    assert_eq!(out, Outcome::Fault("bounds", World::default()));
    // pointers compare equal when they point to the same block
    assert_eq!(get(ptr_eq(pt(0), pt(0))), Ok(1));
    assert_eq!(get(ptr_eq(pt(0), pt(1))), Ok(0));
    assert_eq!(get(ptr_eq(PExp::Nil, pt(7))), Ok(1));
    assert_eq!(get(mk_ptr_ne(pt(0), pt(1))), Ok(1));
}

#[test]
fn records_and_arrays_are_shared_through_pointers() {
    // p0 := record(1, 2); p1 := p0; p1.1 := 9; p2 := record(1, 2);
    // t0 := p0 = p1; t1 := p0 = p2; t2 := p0.1
    let new = |p: u32| {
        let fields = ints(vec![c(1), c(2)]);
        rt(Some(Dst::Ptr(p)), Rt::Alloc(Alloc::Record), fields)
    };
    let prog = block(vec![
        new(0),
        Stm::PMove(1, pt(0)),
        Stm::Store(field(pt(1), 1), int(c(9))),
        new(2),
        mv(0, ptr_eq(pt(0), pt(1))),
        mv(1, ptr_eq(pt(0), pt(2))),
        mv(2, load(field(pt(0), 1))),
    ]);
    let out = exec(&prog, Env::default(), 0, WRAP64);
    let Outcome::Done(end) = out else {
        panic!("{out:?}")
    };
    assert_eq!((end.temps[&0], end.temps[&1], end.temps[&2]), (1, 0, 9));
    // blocks are allocated in order, and a new record holds its values
    assert_eq!(end.blocks[&0], Obj::Words(ints_of(&[1, 9])));
    assert_eq!(end.blocks[&1], Obj::Words(ints_of(&[1, 2])));
    assert_eq!(end.next, 2);
    // the values can be of either sort
    let mixed = vec![int(c(5)), ptr(PExp::Nil), ptr(pt(0))];
    let s = seq(
        new(0),
        rt(Some(Dst::Ptr(1)), Rt::Alloc(Alloc::Record), mixed),
    );
    let out = exec(&s, Env::default(), 0, WRAP64);
    let Outcome::Done(end) = out else {
        panic!("{out:?}")
    };
    let want = vec![Val::Int(5), Val::Ptr(Ptr::Null), Val::Ptr(Ptr::Ref(0))];
    assert_eq!(end.blocks[&1], Obj::Words(want));
    // an array holds n copies of its initial value; n < 0 is a fault
    let arr = |n: i64| {
        rt(
            Some(Dst::Ptr(0)),
            Rt::Alloc(Alloc::Array),
            ints(vec![c(n), c(7)]),
        )
    };
    let out = exec(&arr(3), Env::default(), 0, WRAP64);
    let Outcome::Done(end) = out else {
        panic!("{out:?}")
    };
    assert_eq!(end.blocks[&0], Obj::Words(ints_of(&[7, 7, 7])));
    let out = exec(&arr(-1), Env::default(), 0, WRAP64);
    assert_eq!(out, Outcome::Fault("negative size", World::default()));
    let two_nils = vec![int(c(2)), ptr(PExp::Nil)];
    let nils = rt(Some(Dst::Ptr(0)), Rt::Alloc(Alloc::ArrayPtr), two_nils);
    let out = exec(&nils, Env::default(), 0, WRAP64);
    let Outcome::Done(end) = out else {
        panic!("{out:?}")
    };
    assert_eq!(end.blocks[&0], Obj::Words(vec![Val::Ptr(Ptr::Null); 2]));
}

/// A program with the literals "ab", "", "b" and "\xff".
fn literals() -> Prog {
    let strs = vec![b"ab".to_vec(), vec![], b"b".to_vec(), vec![0xff]];
    Prog {
        strs,
        funs: vec![],
        main: Stm::Nop,
    }
}

fn lit(k: u32) -> Arg {
    ptr(PExp::Str(k))
}

#[test]
fn the_string_functions_follow_the_manual() {
    let start = init(&literals(), b"");
    let to_int = |f: Rt, a: Vec<Arg>| match exec(
        &rt(Some(Dst::Int(0)), f, a),
        start.clone(),
        0,
        WRAP64,
    ) {
        Outcome::Done(e) => Ok(e.temps[&0] as i128),
        Outcome::Fault(n, _) => Err(n),
        o => panic!("{o:?}"),
    };
    assert_eq!(to_int(Rt::Lib(Lib::Size), vec![lit(0)]), Ok(2));
    assert_eq!(to_int(Rt::Lib(Lib::Ord), vec![lit(0)]), Ok(97));
    assert_eq!(to_int(Rt::Lib(Lib::Ord), vec![lit(1)]), Ok(-1));
    assert_eq!(to_int(Rt::Lib(Lib::Not), ints(vec![c(0)])), Ok(1));
    assert_eq!(to_int(Rt::Lib(Lib::Not), ints(vec![c(5)])), Ok(0));
    // lexicographic by unsigned bytes; a proper prefix comes first
    let order = [(0, 2, -1), (2, 0, 1), (0, 0, 0), (1, 0, -1), (3, 0, 1)];
    for (a, b, want) in order {
        let cmp = Rt::Lib(Lib::StringCmp);
        assert_eq!(to_int(cmp, vec![lit(a), lit(b)]), Ok(want));
    }
    assert_eq!(to_int(Rt::Lib(Lib::StringEq), vec![lit(0), lit(0)]), Ok(1));
    assert_eq!(to_int(Rt::Lib(Lib::StringEq), vec![lit(0), lit(2)]), Ok(0));
    let to_str = |f: Rt, a: Vec<Arg>| match exec(
        &rt(Some(Dst::Ptr(0)), f, a),
        start.clone(),
        0,
        WRAP64,
    ) {
        Outcome::Done(e) => Ok(str_of(&e, e.ptrs[&0])),
        Outcome::Fault(n, _) => Err(n),
        o => panic!("{o:?}"),
    };
    assert_eq!(
        to_str(Rt::Lib(Lib::Chr), ints(vec![c(65)])),
        Ok(b"A".to_vec())
    );
    assert_eq!(to_str(Rt::Lib(Lib::Chr), ints(vec![c(256)])), Err("chr"));
    assert_eq!(to_str(Rt::Lib(Lib::Chr), ints(vec![c(-1)])), Err("chr"));
    let both = to_str(Rt::Lib(Lib::Concat), vec![lit(0), lit(2)]);
    assert_eq!(both, Ok(b"abb".to_vec()));
    let sub = |f: i64, n: i64| {
        to_str(Rt::Lib(Lib::Substring), vec![lit(0), int(c(f)), int(c(n))])
    };
    assert_eq!(sub(1, 1), Ok(b"b".to_vec()));
    assert_eq!(sub(2, 0), Ok(vec![]));
    assert_eq!(sub(2, 1), Err("substring"));
    assert_eq!(sub(-1, 1), Err("substring"));
    assert_eq!(sub(0, -1), Err("substring"));
}

#[test]
fn input_and_output_are_events() {
    // print("ab"); p0 := getchar(); p1 := getchar(); p2 := getchar();
    // print(p0)
    let get = |p: u32| rt(Some(Dst::Ptr(p)), Rt::Sys(Sys::Getchar), vec![]);
    let print = |q: PExp| rt(None, Rt::Sys(Sys::Print), vec![ptr(q)]);
    let main = block(vec![
        print(PExp::Str(0)),
        get(0),
        get(1),
        get(2),
        print(pt(0)),
    ]);
    let out = exec(&main, init(&literals(), b"x"), 0, WRAP64);
    let Outcome::Done(end) = out else {
        panic!("{out:?}")
    };
    let x = b"x".to_vec();
    let want = vec![
        Event::Out(b"ab".to_vec()),
        Event::In(Some(b'x')),
        Event::In(None),
        Event::In(None),
        Event::Out(x.clone()),
    ];
    assert_eq!(end.world, saw(want));
    // every string result is a new block, so the two "" differ as pointers
    assert_eq!(str_of(&end, end.ptrs[&0]), x);
    assert_eq!(str_of(&end, end.ptrs[&1]), str_of(&end, end.ptrs[&2]));
    assert_ne!(end.ptrs[&1], end.ptrs[&2]);
    // a fault keeps the events before it
    let chr = rt(None, Rt::Lib(Lib::Chr), ints(vec![c(300)]));
    let bad = seq(print(PExp::Str(0)), chr);
    let out = exec(&bad, init(&literals(), b""), 0, WRAP64);
    let before = saw(vec![Event::Out(b"ab".to_vec())]);
    assert_eq!(out, Outcome::Fault("chr", before));
}

// ----- calls ---------------------------------------------------------------

fn call(d: Option<Dst>, k: u32, a: Vec<Arg>) -> Stm {
    Stm::Call(d, k, args_of(a))
}

fn into(t: u32) -> Option<Dst> {
    Some(Dst::Int(t))
}

#[test]
fn calls_bind_parameters_and_share_memory() {
    use BinOp::*;
    // f(r, x, y) = (r.0 := x; x * y + t7): the callee's t7 is its own, so 0
    let f = || Fun {
        params: vec![Dst::Ptr(0), Dst::Int(0), Dst::Int(1)],
        body: Stm::Store(field(pt(0), 0), int(t(0))),
        result: int(bin(Add, bin(Mul, t(0), t(1)), t(7))),
    };
    let funs = [f()];
    let mut env = heap(vec![Obj::Words(ints_of(&[0]))]);
    env.temps = HashMap::from([(0, 10), (7, 100)]);
    let args = vec![ptr(pt(0)), int(c(6)), int(c(7))];
    let out = run(&call(into(3), 0, args), env.clone(), 8, WRAP64, &funs);
    // the caller's temporaries stay, its destination gets the result, and
    // the callee's store is visible
    let mut end = env.clone();
    end.temps.insert(3, 42);
    end.blocks.insert(0, Obj::Words(ints_of(&[6])));
    assert_eq!(out, Outcome::Done(end));
    // the arguments are evaluated left to right, before the call
    let div0 = || bin(Div, c(1), c(0));
    let ovf = || bin(Mul, c(i64::MIN), c(2));
    let args = vec![ptr(pt(0)), int(div0()), int(ovf())];
    let out = run(&call(None, 0, args), env.clone(), 8, TRAP64, &funs);
    assert_eq!(out, Outcome::Fault("div0", World::default()));
    // a fault in the result is the call's
    let g = Fun {
        params: vec![Dst::Int(0)],
        body: Stm::Nop,
        result: int(bin(Div, c(1), t(0))),
    };
    let s = call(into(0), 0, ints(vec![c(0)]));
    let out = run(&s, Env::default(), 8, WRAP64, &[g]);
    assert_eq!(out, Outcome::Fault("div0", World::default()));
    // a call uses one unit of fuel, and a missing function never returns
    let args = || vec![ptr(PExp::Nil), int(c(1)), int(c(2))];
    let out = run(&call(None, 0, args()), Env::default(), 0, WRAP64, &funs);
    assert_eq!(out, Outcome::Timeout(World::default()));
    let out = run(&call(None, 1, vec![]), Env::default(), 8, WRAP64, &funs);
    assert_eq!(out, Outcome::Timeout(World::default()));
}

/// fact(n) = (if n <= 1 then r := 1 else (r := fact(n - 1); r := n * r); r)
fn fact() -> Fun {
    use BinOp::*;
    let down = call(into(1), 0, ints(vec![bin(Sub, t(0), c(1))]));
    let rec = seq(down, mv(1, bin(Mul, t(0), t(1))));
    Fun {
        params: vec![Dst::Int(0)],
        body: if_(bin(Le, t(0), c(1)), mv(1, c(1)), rec),
        result: int(t(1)),
    }
}

#[test]
fn recursion_uses_fuel() {
    let funs = [fact()];
    let prog = call(into(2), 0, ints(vec![c(5)]));
    // five nested calls need fuel 5
    let out = run(&prog, Env::default(), 4, WRAP64, &funs);
    assert_eq!(out, Outcome::Timeout(World::default()));
    let end = Env {
        temps: HashMap::from([(2, 120)]),
        ..Env::default()
    };
    assert_eq!(
        run(&prog, Env::default(), 5, WRAP64, &funs),
        Outcome::Done(end)
    );
    // endless recursion times out for every fuel
    let again = || call(None, 0, vec![]);
    let forever = [Fun {
        params: vec![],
        body: again(),
        result: int(c(0)),
    }];
    for fuel in [0, 10, 100] {
        let out = run(&again(), Env::default(), fuel, WRAP64, &forever);
        assert_eq!(out, Outcome::Timeout(World::default()));
    }
}

#[test]
fn optimize_prog_optimises_every_function() {
    use BinOp::*;
    // f(x) = (t1 := x + 0; t1 * 1), called from main, which then prints
    // literal 0
    let f = Fun {
        params: vec![Dst::Int(0)],
        body: mv(1, bin(Add, t(0), c(0))),
        result: int(bin(Mul, t(1), c(1))),
    };
    let print = rt(None, Rt::Sys(Sys::Print), vec![lit(0)]);
    let main = seq(call(into(2), 0, ints(vec![c(7)])), print);
    let prog = Prog {
        strs: vec![b"hi".to_vec()],
        funs: vec![f, fact()],
        main,
    };
    let opt = optimize_prog(&[Pass::Simplify], prog, WRAP64);
    assert_eq!(
        format!("{:?}", opt.funs[0].body),
        format!("{:?}", mv(1, t(0)))
    );
    assert_eq!(format!("{:?}", opt.funs[0].result), "Int(Temp(1))");
    // the literals stay, so the program starts the same way
    let mut end = init(&opt, b"");
    end.temps.insert(2, 7);
    end.world.events.push(Event::Out(b"hi".to_vec()));
    let out = run(&opt.main, init(&opt, b""), 4, WRAP64, &opt.funs);
    assert_eq!(out, Outcome::Done(end));
}

// ----- the outside world ---------------------------------------------------

fn flush() -> Stm {
    Stm::RtCall(None, Rt::Sys(Sys::Flush), Args::Nil)
}

#[test]
fn events_and_exit_are_observable() {
    use BinOp::*;
    // `while 1 do flush()` and `while 1 do ()` both run out of every fuel,
    // but only the first produces events: they are not equivalent
    let loud = while_(c(1), flush());
    let quiet = while_(c(1), Stm::Nop);
    let flushes = |n: usize| saw(vec![Event::Flush; n]);
    let go = |s: &Stm| exec(s, Env::default(), 3, WRAP64);
    assert_eq!(go(&loud), Outcome::Timeout(flushes(3)));
    assert_eq!(go(&quiet), Outcome::Timeout(flushes(0)));
    // the events before a fault are kept
    let prog = seq(flush(), mv(0, bin(Div, c(1), c(0))));
    assert_eq!(go(&prog), Outcome::Fault("div0", flushes(1)));
    // `exit` in a function ends the whole program
    let exit3 = rt(None, Rt::Sys(Sys::Exit), ints(vec![c(3)]));
    let body = seq(flush(), exit3);
    let f = Fun {
        params: vec![],
        body,
        result: int(c(0)),
    };
    let main = seq(call(None, 0, vec![]), mv(0, c(99)));
    let out = run(&main, Env::default(), 4, WRAP64, &[f]);
    assert_eq!(out, Outcome::Exit(3, flushes(1)));
    // unrolling keeps every flush, in order
    let step = seq(flush(), mv(0, bin(Add, t(0), c(1))));
    let lp = || seq(mv(0, c(0)), while_(bin(Lt, t(0), c(3)), copy_stm(&step)));
    let out = optimize(&[Pass::Unroll { max_body: 100 }], lp(), WRAP64);
    let got = exec(&out, Env::default(), 8, WRAP64);
    assert_eq!(events(&got), &flushes(3).events[..]);
    assert_eq!(
        exec(&out, Env::default(), 8, WRAP64),
        exec(&lp(), Env::default(), 8, WRAP64)
    );
}

#[test]
fn check_prog_follows_the_type_checker() {
    let ok = |funs: Vec<Fun>, main: Stm| {
        check_prog(&Prog {
            strs: vec![],
            funs,
            main,
        })
    };
    let fun = |params: Vec<Dst>, result: Arg| Fun {
        params,
        body: Stm::Nop,
        result,
    };
    let f = || fun(vec![Dst::Int(0), Dst::Int(1)], int(t(0)));
    assert!(ok(vec![f()], call(into(0), 0, ints(vec![c(1), c(2)]))));
    // a missing function, or the wrong number of arguments
    assert!(!ok(vec![f()], call(None, 1, vec![])));
    assert!(!ok(vec![f()], call(None, 0, ints(vec![c(1)]))));
    // arguments and results of the right sorts
    let g = || fun(vec![Dst::Ptr(0)], ptr(pt(0)));
    assert!(ok(
        vec![g()],
        call(Some(Dst::Ptr(1)), 0, vec![ptr(PExp::Nil)])
    ));
    assert!(ok(vec![g()], call(None, 0, vec![ptr(PExp::Nil)])));
    assert!(!ok(vec![g()], call(None, 0, ints(vec![c(0)]))));
    assert!(!ok(vec![g()], call(into(1), 0, vec![ptr(PExp::Nil)])));
    // a `break` must be inside a loop of its own function ...
    assert!(ok(vec![], while_(c(1), Stm::Break(0))));
    assert!(!ok(vec![], Stm::Break(0)));
    assert!(!ok(vec![], while_(c(1), Stm::Break(1))));
    let h = || Fun {
        params: vec![],
        body: Stm::Break(0),
        result: int(c(0)),
    };
    assert!(!ok(vec![h()], Stm::Nop));
    // ... and a loop around the call does not count
    assert!(!ok(vec![h()], while_(c(1), call(None, 0, vec![]))));
    // `Break(1)` in a `while` condition belongs to the enclosing loop
    assert!(ok(
        vec![],
        while_(c(1), mk_while_pre(Stm::Break(1), c(1), Stm::Nop))
    ));
    // the runtime functions take their own numbers and sorts of arguments,
    // and a result goes to a temporary of its sort
    assert!(ok(vec![], rt(None, Rt::Sys(Sys::Exit), ints(vec![c(0)]))));
    assert!(!ok(vec![], rt(None, Rt::Sys(Sys::Exit), vec![])));
    assert!(!ok(vec![], rt(into(0), Rt::Sys(Sys::Flush), vec![])));
    assert!(ok(vec![], rt(into(0), Rt::Lib(Lib::Size), vec![lit(0)])));
    assert!(!ok(
        vec![],
        rt(into(0), Rt::Lib(Lib::Size), ints(vec![c(0)]))
    ));
    let p0 = Some(Dst::Ptr(0));
    assert!(!ok(vec![], rt(p0, Rt::Lib(Lib::Size), vec![lit(0)])));
    assert!(ok(vec![], rt(None, Rt::Sys(Sys::Getchar), vec![])));
    let arr = |v: Arg| vec![int(c(2)), v];
    let ints_of_n = Rt::Alloc(Alloc::Array);
    let ptrs_of_n = Rt::Alloc(Alloc::ArrayPtr);
    assert!(ok(vec![], rt(p0, ints_of_n, arr(int(c(0))))));
    assert!(!ok(vec![], rt(p0, ints_of_n, arr(lit(0)))));
    assert!(ok(vec![], rt(p0, ptrs_of_n, arr(lit(0)))));
    // a record takes any number of values, of either sort, and is a pointer
    let rec = || vec![int(c(1)), lit(0)];
    let new = |d: Option<Dst>| rt(d, Rt::Alloc(Alloc::Record), rec());
    assert!(ok(vec![], new(Some(Dst::Ptr(0)))));
    assert!(ok(vec![], rt(None, Rt::Alloc(Alloc::Record), vec![])));
    assert!(!ok(vec![], new(into(0))));
}

#[test]
fn pipeline_trace() {
    use BinOp::*;
    let prog = seq(
        if_(
            bin(Eq, c(1), c(1)),
            mv(0, bin(Add, t(0), c(0))),
            mv(0, c(9)),
        ),
        while_(c(0), mv(1, c(1))),
    );
    let passes = vec![Pass::Simplify, Pass::FoldBranches];
    let trace = run_pipeline(&passes, prog, WRAP64);
    assert_eq!(trace.len(), 3);
    assert_eq!(format!("{:?}", trace[2]), format!("{:?}", mv(0, t(0))));
}

// ----- random differential testing ------------------------------------------

struct Rng(u64);

impl Rng {
    fn next(&mut self) -> u64 {
        // xorshift64*
        self.0 ^= self.0 >> 12;
        self.0 ^= self.0 << 25;
        self.0 ^= self.0 >> 27;
        self.0.wrapping_mul(0x2545_f491_4f6c_dd1d)
    }
    fn below(&mut self, n: u64) -> u64 {
        self.next() % n
    }
}

const OPS: [BinOp; 8] = [
    BinOp::Add,
    BinOp::Sub,
    BinOp::Mul,
    BinOp::Div,
    BinOp::Lt,
    BinOp::Le,
    BinOp::Eq,
    BinOp::Ne,
];

const CONSTS: [i64; 10] = [
    0,
    1,
    2,
    -1,
    3,
    7,
    i64::MAX,
    i64::MIN,
    i32::MAX as i64,
    1 << 32,
];

fn gen_exp(r: &mut Rng, depth: u32) -> Exp {
    match if depth == 0 { r.below(2) } else { r.below(9) } {
        0 => c(CONSTS[r.below(10) as usize]),
        1 => t(r.below(3) as u32),
        2 => load(field(gen_pexp(r, depth - 1), r.below(3) as u32)),
        // bias towards shapes the rules look for
        3 => bin(BinOp::Add, gen_exp(r, depth - 1), c(r.below(4) as i64 - 1)),
        4 => {
            // shapes the identity and reassociation rules match
            let x = gen_exp(r, depth - 1);
            let k = r.below(5) as i64 - 2;
            match r.below(4) {
                0 => bin(BinOp::Mul, x, c(0)),
                1 => bin(BinOp::Sub, copy_exp(&x), x),
                2 => bin(OPS[4 + r.below(4) as usize], copy_exp(&x), x),
                _ => bin(
                    BinOp::Add,
                    bin(BinOp::Add, x, c(k)),
                    c(r.below(5) as i64 - 2),
                ),
            }
        }
        5 => load(elem(gen_pexp(r, depth - 1), gen_index(r, depth - 1))),
        6 => ptr_eq(gen_pexp(r, depth - 1), gen_pexp(r, depth - 1)),
        _ => bin(
            OPS[r.below(8) as usize],
            gen_exp(r, depth - 1),
            gen_exp(r, depth - 1),
        ),
    }
}

/// An index: mostly small, so in the bounds of `gen_env`'s arrays or just
/// outside them.
fn gen_index(r: &mut Rng, depth: u32) -> Exp {
    match r.below(3) {
        0 => gen_exp(r, depth),
        _ => c(r.below(4) as i64 - 1),
    }
}

fn gen_pexp(r: &mut Rng, depth: u32) -> PExp {
    match if depth == 0 { r.below(3) } else { r.below(5) } {
        0 => PExp::Nil,
        1 => pt(r.below(3) as u32),
        2 => PExp::Str(r.below(2) as u32),
        3 => pload(field(gen_pexp(r, depth - 1), r.below(3) as u32)),
        _ => pload(elem(gen_pexp(r, depth - 1), gen_index(r, depth - 1))),
    }
}

fn gen_val(r: &mut Rng) -> Arg {
    match r.below(3) {
        0 => ptr(gen_pexp(r, 1)),
        _ => int(gen_exp(r, 2)),
    }
}

/// A runtime call with arguments of the right sorts.  Sizes are small, and
/// `concat` appends a literal, so that strings grow slowly.
fn gen_rt(r: &mut Rng) -> Stm {
    let s = |r: &mut Rng| ptr(gen_pexp(r, 1));
    let small = |r: &mut Rng| int(c(r.below(4) as i64 - 1));
    let i = |r: &mut Rng| int(gen_exp(r, 1));
    let pd = Some(Dst::Ptr(r.below(3) as u32));
    let id = into(r.below(3) as u32);
    match r.below(13) {
        0 => rt(None, Rt::Sys(Sys::Print), vec![s(r)]),
        1 => rt(pd, Rt::Sys(Sys::Getchar), vec![]),
        2 => rt(id, Rt::Lib(Lib::Ord), vec![s(r)]),
        3 => rt(pd, Rt::Lib(Lib::Chr), vec![i(r)]),
        4 => rt(id, Rt::Lib(Lib::Size), vec![s(r)]),
        5 => rt(pd, Rt::Lib(Lib::Substring), vec![s(r), small(r), small(r)]),
        6 => rt(pd, Rt::Lib(Lib::Concat), vec![s(r), lit(r.below(2) as u32)]),
        7 => rt(id, Rt::Lib(Lib::StringCmp), vec![s(r), s(r)]),
        8 => rt(id, Rt::Lib(Lib::StringEq), vec![s(r), s(r)]),
        9 => rt(id, Rt::Lib(Lib::Not), vec![i(r)]),
        10 => {
            let fields = (0..r.below(4)).map(|_| gen_val(r)).collect();
            rt(pd, Rt::Alloc(Alloc::Record), fields)
        }
        11 => rt(pd, Rt::Alloc(Alloc::Array), vec![small(r), i(r)]),
        _ => rt(pd, Rt::Alloc(Alloc::ArrayPtr), vec![small(r), s(r)]),
    }
}

/// The signatures of the functions a statement may call: parameters, and
/// whether the result is a pointer.
type Sigs = [(Vec<Dst>, bool)];

fn gen_stm(r: &mut Rng, depth: u32) -> Stm {
    gen_stm_in(r, depth, &[], 0..0)
}

/// A statement that may call the functions in `callees`.
fn gen_stm_in(
    r: &mut Rng,
    depth: u32,
    sigs: &Sigs,
    callees: std::ops::Range<u32>,
) -> Stm {
    if !callees.is_empty() && r.below(5) == 0 {
        let k = callees.start
            + r.below((callees.end - callees.start) as u64) as u32;
        let (params, ptr_result) = &sigs[k as usize];
        let d = match r.below(3) {
            0 => None,
            _ if *ptr_result => Some(Dst::Ptr(r.below(3) as u32)),
            _ => into(r.below(3) as u32),
        };
        let args = params
            .iter()
            .map(|p| match p {
                Dst::Int(_) => int(gen_exp(r, 1)),
                Dst::Ptr(_) => ptr(gen_pexp(r, 1)),
            })
            .collect();
        return call(d, k, args);
    }
    let gen_stm =
        |r: &mut Rng, depth: u32| gen_stm_in(r, depth, sigs, callees.clone());
    match if depth == 0 { r.below(4) } else { r.below(12) } {
        0 => mv(r.below(3) as u32, gen_exp(r, 2)),
        1 => match r.below(2) {
            0 => {
                let k = r.below(3) as u32;
                Stm::Store(field(gen_pexp(r, 1), k), gen_val(r))
            }
            _ => Stm::Store(elem(gen_pexp(r, 1), gen_index(r, 1)), gen_val(r)),
        },
        2 => Stm::PMove(r.below(3) as u32, gen_pexp(r, 2)),
        3 => gen_rt(r),
        4 => seq(gen_stm(r, depth - 1), gen_stm(r, depth - 1)),
        5 => if_(gen_exp(r, 2), gen_stm(r, depth - 1), gen_stm(r, depth - 1)),
        // `flush()`, a conditional `exit`, or nothing
        6 => match r.below(4) {
            0 => flush(),
            1 => {
                let code = vec![int(gen_exp(r, 1))];
                let exit = rt(None, Rt::Sys(Sys::Exit), code);
                if_(gen_exp(r, 1), exit, Stm::Nop)
            }
            _ => Stm::Nop,
        },
        // a conditional `break`; outside a loop it ends the program
        7 => {
            let n = [0, 0, 1][r.below(3) as usize];
            if_(gen_exp(r, 1), Stm::Break(n), Stm::Nop)
        }
        // a `for` on temporaries of its own; the bounds are small, or may fault
        8 => {
            let i = 5 + 2 * depth;
            let bound = |r: &mut Rng| match r.below(4) {
                0 => gen_exp(r, 1),
                _ => c(r.below(4) as i64 - 1),
            };
            let (lo, hi) = (bound(r), bound(r));
            mk_for(i, i + 1, lo, hi, gen_stm(r, depth - 1))
        }
        // a `while` whose condition needs statements: they count down `k`
        9 => {
            let k = 3 + r.below(2) as u32;
            let pre =
                seq(mv(k, bin(BinOp::Sub, t(k), c(1))), gen_stm(r, depth - 1));
            let body = gen_stm(r, depth - 1);
            seq(
                mv(k, c(r.below(5) as i64)),
                mk_while_pre(pre, bin(BinOp::Lt, c(-1), t(k)), body),
            )
        }
        // a loop on a dedicated counter, so most runs terminate
        _ => {
            let k = 3 + r.below(2) as u32;
            seq(
                mv(k, c(r.below(5) as i64)),
                while_(
                    bin(BinOp::Lt, c(0), t(k)),
                    seq(
                        gen_stm(r, depth - 1),
                        mv(k, bin(BinOp::Sub, t(k), c(1))),
                    ),
                ),
            )
        }
    }
}

/// Random integer temporaries 0..3; the literals "ab" and "" in blocks 0
/// and 1, then a record, an array of integers and an array of pointers;
/// pointer temporaries 0..3 pointing to some of them or `nil`; and a short
/// input.
fn gen_env(r: &mut Rng) -> Env {
    let mut env = Env::default();
    for i in 0..3 {
        env.temps.insert(
            i,
            [0, 1, -1, 5, i64::MAX, i64::MIN, i32::MAX as i64]
                [r.below(7) as usize],
        );
    }
    let blocks = [
        Obj::Bytes(b"ab".to_vec()),
        Obj::Bytes(vec![]),
        Obj::Words(vec![Val::Int(5), Val::Ptr(Ptr::Ref(3))]),
        Obj::Words(ints_of(&[1, -1, 7])),
        Obj::Words(vec![Val::Ptr(Ptr::Ref(2)), Val::Ptr(Ptr::Null)]),
    ];
    for (b, o) in blocks.into_iter().enumerate() {
        env.blocks.insert(b, o);
    }
    env.next = 5;
    let ptrs = [
        Ptr::Null,
        Ptr::Ref(0),
        Ptr::Ref(2),
        Ptr::Ref(3),
        Ptr::Ref(4),
    ];
    for i in 0..3 {
        env.ptrs.insert(i, ptrs[r.below(5) as usize]);
    }
    env.world.input = [&b""[..], b"x", b"yz"][r.below(3) as usize].to_vec();
    env
}

const NFUNS: u32 = 3;

const PARAMS: [&[Dst]; 4] = [
    &[],
    &[Dst::Int(0)],
    &[Dst::Int(0), Dst::Int(1)],
    &[Dst::Ptr(0), Dst::Int(0)],
];

/// Three functions and a main statement.  A function calls only those
/// after it, so that most runs end.
fn gen_prog(r: &mut Rng) -> Prog {
    let sigs: Vec<(Vec<Dst>, bool)> = (0..NFUNS)
        .map(|_| (PARAMS[r.below(4) as usize].to_vec(), r.below(4) == 0))
        .collect();
    let funs = (0..NFUNS)
        .map(|j| Fun {
            params: sigs[j as usize].0.clone(),
            body: gen_stm_in(r, 2, &sigs, j + 1..NFUNS),
            result: match sigs[j as usize].1 {
                true => ptr(gen_pexp(r, 1)),
                false => int(gen_exp(r, 2)),
            },
        })
        .collect();
    let main = gen_stm_in(r, 3, &sigs, 0..NFUNS);
    Prog {
        strs: vec![b"ab".to_vec(), vec![]],
        funs,
        main,
    }
}

fn copy_prog(p: &Prog) -> Prog {
    let copy = |f: &Fun| Fun {
        params: f.params.clone(),
        body: copy_stm(&f.body),
        result: copy_arg(&f.result),
    };
    Prog {
        strs: p.strs.clone(),
        funs: p.funs.iter().map(copy).collect(),
        main: copy_stm(&p.main),
    }
}

#[test]
fn random_programs_with_functions_are_equivalent() {
    let passes = vec![
        Pass::Simplify,
        Pass::FoldBranches,
        Pass::Unroll { max_body: 12 },
        Pass::Simplify,
        Pass::FoldBranches,
    ];
    let fuel = 64;
    let mut r = Rng(0x5eed_1234_abcd_0002);
    let (mut finished, mut changed, mut wf) = (0, 0, 0);
    let calls_before = CALLS.with(|c| c.get());
    for _ in 0..1500 {
        let mode = MODES[r.below(4) as usize];
        let prog = gen_prog(&mut r);
        let shown = format!("{prog:?}");
        let opt = optimize_prog(&passes, copy_prog(&prog), mode);
        assert!(
            size(&opt.main) <= 2 * size(&prog.main),
            "size bound: {shown}"
        );
        for (a, b) in prog.funs.iter().zip(&opt.funs) {
            assert!(size(&b.body) <= 2 * size(&a.body), "size bound: {shown}");
        }
        if format!("{opt:?}") != shown {
            changed += 1;
        }
        // optimising keeps a program well-formed
        if check_prog(&prog) {
            wf += 1;
            assert!(check_prog(&opt), "{shown}\n=> {opt:?}");
        }
        for _ in 0..4 {
            let env = gen_env(&mut r);
            let a = run(&prog.main, env.clone(), fuel, mode, &prog.funs);
            let b = run(&opt.main, env.clone(), fuel, mode, &opt.funs);
            // as for statements: the same fuel one way, twice the other way
            finished += !matches!(a, Outcome::Timeout(_)) as u32;
            assert!(
                approx(&a, &b),
                "{mode:?} {shown}\n=> {opt:?}\n{env:?}\n{a:?}\n{b:?}"
            );
            let a2 = run(&prog.main, env.clone(), 2 * fuel, mode, &prog.funs);
            assert!(
                approx(&b, &a2),
                "{mode:?} {shown}\n=> {opt:?}\n{env:?}\n{b:?}\n{a2:?}"
            );
        }
    }
    let calls = CALLS.with(|c| c.get()) - calls_before;
    assert!(finished > 2000, "only {finished} finished runs");
    assert!(changed > 500, "only {changed} programs changed");
    assert!(calls > 3000, "only {calls} calls");
    assert!(wf > 100, "only {wf} well-formed programs");
}

#[test]
fn random_programs_are_equivalent() {
    let passes = vec![
        Pass::Simplify,
        Pass::FoldBranches,
        Pass::Unroll { max_body: 12 },
        Pass::Simplify,
        Pass::FoldBranches,
    ];
    let fuel = 64;
    let mut r = Rng(0x5eed_1234_abcd_0001);
    let (mut finished, mut faulted, mut broke, mut changed) = (0, 0, 0, 0);
    let (mut exited, mut with_events, mut memory_faults) = (0, 0, 0);
    for _ in 0..4000 {
        let mode = MODES[r.below(4) as usize];
        let prog = gen_stm(&mut r, 3);
        let shown = format!("{prog:?}");
        let n = size(&prog);
        let trace = run_pipeline(&passes, prog, mode);
        let (orig, opt) = (&trace[0], trace.last().unwrap());
        assert!(size(opt) <= 2 * n, "size bound: {shown}");
        if format!("{opt:?}") != shown {
            changed += 1;
        }
        for _ in 0..4 {
            let env = gen_env(&mut r);
            let a = exec(orig, env.clone(), fuel, mode);
            let b = exec(opt, env.clone(), fuel, mode);
            // the optimised program gets as far as the original with the
            // same fuel: it finishes the same way, or, if the original runs
            // out of fuel, it has at least the original's events ...
            if !matches!(a, Outcome::Timeout(_)) {
                finished += 1;
                faulted += matches!(a, Outcome::Fault(..)) as u32;
                broke += matches!(a, Outcome::Break(..)) as u32;
                exited += matches!(a, Outcome::Exit(..)) as u32;
                let memory = matches!(a, Outcome::Fault("nil" | "bounds", _));
                memory_faults += memory as u32;
            }
            with_events += !events(&a).is_empty() as u32;
            assert!(
                approx(&a, &b),
                "{mode:?} {shown}\n=> {opt:?}\n{env:?}\n{a:?}\n{b:?}"
            );
            // ... and the original gets as far as the optimised one with
            // twice the fuel (one unrolling pass)
            let a2 = exec(orig, env.clone(), 2 * fuel, mode);
            assert!(
                approx(&b, &a2),
                "{mode:?} {shown}\n=> {opt:?}\n{env:?}\n{b:?}\n{a2:?}"
            );
        }
    }
    // make sure the test is not vacuous
    assert!(finished > 4000, "only {finished} finished runs");
    assert!(faulted > 500, "only {faulted} faulting runs");
    assert!(
        memory_faults > 200,
        "only {memory_faults} nil or bounds faults"
    );
    assert!(broke > 500, "only {broke} runs ending in a break");
    assert!(exited > 100, "only {exited} runs ending in exit");
    assert!(with_events > 500, "only {with_events} runs with events");
    assert!(changed > 1000, "only {changed} programs changed");
}
