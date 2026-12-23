// SPDX-License-Identifier: LicenseRef-MITNC-1.0

//! An interpreter of the IR, as `tiger_opt::sem` runs it, on the IR's
//! memory of a `State`.

use std::cell::Cell;

use tiger_opt::ir::{
    Addr, Alloc, Arg, Args, BinOp, Dst, Exp, Fun, PExp, Prog, Rt, Stm,
};
use tiger_opt::lir::LRt;
use tiger_opt::sem::{Fault, Mode, Overflow};

use crate::runtime::{RtVal, Stop, runtime};
use crate::state::{
    Event, Obj, State, V, enter, leave, literal, read, read_ptr, start, wrap,
};

/// How a program ends.
#[derive(Debug, PartialEq)]
pub enum End {
    /// The main statement finished.
    Done,
    Fault(Fault),
    Exit(i128),
    /// Out of fuel.
    Timeout,
}

/// What a run produced: the output, and how it ended.
#[derive(Debug)]
pub struct Run {
    pub output: Vec<u8>,
    pub end: End,
}

/// Run `prog` on `input`.  Each iteration of a loop and each call uses a
/// unit of `fuel`.
pub fn run(prog: &Prog, input: &[u8], mode: Mode, fuel: u64) -> Run {
    let mut st = start(&prog.strs, input, mode);
    let end = match run_ir(&prog.main, &mut st, fuel, &prog.funs, mode) {
        IrEnd::Done => End::Done,
        IrEnd::Break(n) => panic!("Break({n}) left the main statement"),
        IrEnd::Fault(f) => End::Fault(f),
        IrEnd::Exit(c) => End::Exit(c),
        IrEnd::Timeout => End::Timeout,
    };
    let output = st
        .events
        .into_iter()
        .flat_map(|e| match e {
            Event::Out(s) => s,
            Event::Flush | Event::In(_) => vec![],
        })
        .collect();
    Run { output, end }
}

/// The characters of the IR's string at `p`.
pub fn ir_str(st: &State, p: u64) -> Vec<u8> {
    if p == 0 { vec![] } else { st.strs[&p].clone() }
}

/// The block and the word an address finds: the pointer, then the index,
/// then the `nil` and bounds checks.
pub fn eval_addr(a: &Addr, st: &State, m: Mode) -> Result<(u64, usize), Fault> {
    match a {
        Addr::Field(p, k) => match peval(p, st, m)? {
            0 => Err(Fault::Nil),
            b => Ok((b, *k as usize)),
        },
        Addr::Elem(p, i) => {
            let b = peval(p, st, m)?;
            let v = eval(i, st, m)?;
            if b == 0 {
                return Err(Fault::Nil);
            }
            if v < 0 || v >= st.mem[&b].words.len() as i128 {
                return Err(Fault::Bounds);
            }
            Ok((b, v as usize))
        }
    }
}

fn load(a: &Addr, st: &State, m: Mode) -> Result<V, Fault> {
    let (b, k) = eval_addr(a, st, m)?;
    Ok(st.mem[&b].words[k])
}

pub fn peval(p: &PExp, st: &State, m: Mode) -> Result<u64, Fault> {
    Ok(match p {
        PExp::Nil => 0,
        PExp::Temp(x) => read_ptr(st, *x),
        PExp::Str(k) => literal(*k),
        PExp::Load(a) => match load(a, st, m)? {
            V::P(x) => x,
            V::I(_) => unreachable!("an ill-typed load"),
        },
    })
}

pub fn eval(e: &Exp, st: &State, m: Mode) -> Result<i128, Fault> {
    let fin = |v: i128| {
        if wrap(v, m) == v {
            Ok(v)
        } else {
            match m.overflow {
                Overflow::Wrap => Ok(wrap(v, m)),
                Overflow::Trap => Err(Fault::Overflow),
            }
        }
    };
    Ok(match e {
        Exp::Const(c) => wrap(*c as i128, m),
        Exp::Temp(t) => read(st, *t, m),
        Exp::BinOp(op, a, b) => {
            let (x, y) = (eval(a, st, m)?, eval(b, st, m)?);
            match op {
                BinOp::Add => fin(x + y)?,
                BinOp::Sub => fin(x - y)?,
                BinOp::Mul => fin(x * y)?,
                BinOp::Div if y == 0 => return Err(Fault::DivByZero),
                BinOp::Div => fin(x / y)?,
                BinOp::Lt => (x < y) as i128,
                BinOp::Le => (x <= y) as i128,
                BinOp::Eq => (x == y) as i128,
                BinOp::Ne => (x != y) as i128,
            }
        }
        Exp::PtrEq(p, q) => (peval(p, st, m)? == peval(q, st, m)?) as i128,
        Exp::Load(a) => match load(a, st, m)? {
            V::I(x) => wrap(x as i128, m),
            V::P(_) => unreachable!("an ill-typed load"),
        },
    })
}

pub fn arg_val(x: &Arg, st: &State, m: Mode) -> Result<V, Fault> {
    Ok(match x {
        Arg::Int(e) => V::I(eval(e, st, m)? as i64),
        Arg::Ptr(p) => V::P(peval(p, st, m)?),
    })
}

/// The values of the arguments, left to right.
pub fn arg_vals(a: &Args, st: &State, m: Mode) -> Result<Vec<V>, Fault> {
    let mut vs = Vec::new();
    let mut rest = a;
    while let Args::Cons(x, r) = rest {
        vs.push(arg_val(x, st, m)?);
        rest = r;
    }
    Ok(vs)
}

/// Assign a value to a temporary or a register of its sort.
pub fn assign(d: &Dst, v: V, st: &mut State) {
    match (d, v) {
        (Dst::Int(t), V::I(i)) => {
            st.regs.insert(*t, i);
        }
        (Dst::Ptr(x), V::P(p)) => {
            st.ptrs.insert(*x, p);
        }
        _ => unreachable!("an ill-sorted assignment"),
    }
}

/// The statements without control flow or calls of Tiger functions.
pub fn exec(s: &Stm, st: &mut State, m: Mode) -> Result<(), Stop> {
    match s {
        Stm::Nop => {}
        Stm::Move(t, e) => {
            let v = eval(e, st, m)?;
            st.regs.insert(*t, v as i64);
        }
        Stm::PMove(x, p) => {
            let v = peval(p, st, m)?;
            st.ptrs.insert(*x, v);
        }
        Stm::Store(a, v) => {
            // the place first, then the value
            let (b, k) = eval_addr(a, st, m)?;
            let x = arg_val(v, st, m)?;
            st.mem.get_mut(&b).unwrap().words[k] = x;
        }
        Stm::Seq(a, b) => {
            exec(a, st, m)?;
            exec(b, st, m)?;
        }
        Stm::RtCall(d, Rt::Alloc(k), a) => {
            // the values, left to right, then a new block: a record holds
            // them, an array `n` copies of the second
            let vs = arg_vals(a, st, m)?;
            let (array, words) = match k {
                Alloc::Record => (false, vs),
                Alloc::Array | Alloc::ArrayPtr => {
                    let V::I(n) = vs[0] else {
                        unreachable!("a length")
                    };
                    if n < 0 {
                        return Err(Stop::Fault(Fault::NegativeSize));
                    }
                    (true, vec![vs[1]; n as usize])
                }
            };
            let b = st.new_block();
            st.mem.insert(b, Obj { array, words });
            let Some(Dst::Ptr(x)) = d else {
                unreachable!("an ill-typed allocation")
            };
            st.ptrs.insert(*x, b);
        }
        Stm::RtCall(d, f, a) => {
            let f = match f {
                Rt::Sys(g) => LRt::Sys(*g),
                Rt::Lib(g) => LRt::Lib(*g),
                Rt::Alloc(_) => unreachable!("handled above"),
            };
            // the arguments, left to right
            let mut vs = Vec::new();
            for v in arg_vals(a, st, m)? {
                vs.push(match v {
                    V::I(i) => RtVal::I(i as i128),
                    V::P(p) => RtVal::S(ir_str(st, p)),
                });
            }
            // a new string is a new block
            let v = match runtime(f, &vs, st)? {
                Some(RtVal::S(x)) => {
                    let b = st.new_block();
                    st.strs.insert(b, x);
                    Some(V::P(b))
                }
                Some(RtVal::I(i)) => Some(V::I(i as i64)),
                None => None,
            };
            match (d, v) {
                (Some(d), Some(v)) => assign(d, v, st),
                (None, _) => {}
                _ => unreachable!("an ill-typed call"),
            }
        }
        _ => unreachable!("not straight-line"),
    }
    Ok(())
}

/// How a run of the IR ends.
#[derive(Debug, PartialEq)]
pub enum IrEnd {
    Done,
    Break(u32),
    Fault(Fault),
    Exit(i128),
    Timeout,
}

thread_local! {
    /// The calls of Tiger functions that have returned on this thread,
    /// those made by a callee, and how deep in calls the run is.
    static RETURNS: Cell<u64> = const { Cell::new(0) };
    static NESTED: Cell<u64> = const { Cell::new(0) };
    static DEPTH: Cell<u64> = const { Cell::new(0) };
}

/// The calls that have returned on this thread so far, and those of them
/// that a callee made: for tests to show that they made such calls.
pub fn returns() -> (u64, u64) {
    (RETURNS.with(Cell::get), NESTED.with(Cell::get))
}

/// The IR with `If`, `While`, `Break` and calls, as `tiger_opt::sem` runs it:
/// each iteration of a loop and each call uses a unit of fuel, and the body
/// gets the rest.
pub fn run_ir(
    s: &Stm,
    st: &mut State,
    fuel: u64,
    fs: &[Fun],
    m: Mode,
) -> IrEnd {
    match s {
        Stm::Seq(a, b) => match run_ir(a, st, fuel, fs, m) {
            IrEnd::Done => run_ir(b, st, fuel, fs, m),
            o => o,
        },
        Stm::If(c, a, b) => match eval(c, st, m) {
            Ok(0) => run_ir(b, st, fuel, fs, m),
            Ok(_) => run_ir(a, st, fuel, fs, m),
            Err(f) => IrEnd::Fault(f),
        },
        // a Rust loop, not a recursive call for each iteration, so that a
        // long loop does not overflow the test's stack
        Stm::While(c, b) => {
            let mut fuel = fuel;
            loop {
                match eval(c, st, m) {
                    Ok(0) => return IrEnd::Done,
                    Ok(_) if fuel == 0 => return IrEnd::Timeout,
                    Ok(_) => fuel -= 1,
                    Err(f) => return IrEnd::Fault(f),
                }
                match run_ir(b, st, fuel, fs, m) {
                    IrEnd::Done => {}
                    IrEnd::Break(0) => return IrEnd::Done,
                    IrEnd::Break(n) => return IrEnd::Break(n - 1),
                    o => return o,
                }
            }
        }
        Stm::Break(n) => IrEnd::Break(*n),
        Stm::Call(d, k, a) => {
            let vs = match arg_vals(a, st, m) {
                Ok(vs) => vs,
                Err(f) => return IrEnd::Fault(f),
            };
            let Some(fun) = fs.get(*k as usize) else {
                return IrEnd::Timeout;
            };
            if fuel == 0 {
                return IrEnd::Timeout;
            }
            let caller = enter(st);
            for (p, v) in fun.params.iter().zip(vs) {
                assign(p, v, st);
            }
            DEPTH.with(|n| n.set(n.get() + 1));
            let end = run_ir(&fun.body, st, fuel - 1, fs, m);
            DEPTH.with(|n| n.set(n.get() - 1));
            match end {
                IrEnd::Done | IrEnd::Break(_) => {}
                o => return o,
            }
            let v = match arg_val(&fun.result, st, m) {
                Ok(v) => v,
                Err(f) => return IrEnd::Fault(f),
            };
            leave(st, caller);
            if let Some(d) = d {
                assign(d, v, st);
            }
            RETURNS.with(|n| n.set(n.get() + 1));
            if DEPTH.with(|n| n.get()) > 0 {
                NESTED.with(|n| n.set(n.get() + 1));
            }
            IrEnd::Done
        }
        _ => match exec(s, st, m) {
            Ok(()) => IrEnd::Done,
            Err(Stop::Fault(f)) => IrEnd::Fault(f),
            Err(Stop::Exit(c)) => IrEnd::Exit(c),
        },
    }
}
