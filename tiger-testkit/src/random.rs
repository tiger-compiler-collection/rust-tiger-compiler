// SPDX-License-Identifier: LicenseRef-MITNC-1.0

//! Random programs of the IR for the differential tests, with their
//! certificates, and the start states for them.  Each generator gives
//! well-typed code; most also give faults, `break`s and loops that do not
//! end.

use tiger_opt::ir::{
    Addr, Alloc, Arg, Args, BinOp, Dst, Exp, Fun, Lib, PExp, Prog, Rt, Stm, Sys,
};
use tiger_opt::pipeline::Pass;
use tiger_opt::sem::{Mode, Overflow, Width};
use tiger_opt::shape::{Cert, FunTys, Shape, Ty};

use crate::state::{
    Obj, State, V, block_addr, layout, layout_str, literal, wrap,
};

/// A small pseudo-random generator (xorshift), so that each test is the
/// same on every run.
pub struct Rng(pub u64);

impl Rng {
    pub fn below(&mut self, n: u64) -> u64 {
        self.0 ^= self.0 >> 12;
        self.0 ^= self.0 << 25;
        self.0 ^= self.0 >> 27;
        self.0.wrapping_mul(0x2545_f491_4f6c_dd1d) % n
    }
}

/// The four modes: both widths, and both kinds of overflow.
pub const MODES: [Mode; 4] = [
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

pub const OPS: [BinOp; 8] = [
    BinOp::Add,
    BinOp::Sub,
    BinOp::Mul,
    BinOp::Div,
    BinOp::Lt,
    BinOp::Le,
    BinOp::Eq,
    BinOp::Ne,
];

pub const VALUES: [i64; 9] = [
    0,
    1,
    -1,
    2,
    7,
    i64::MAX,
    i64::MIN,
    i32::MAX as i64,
    i32::MIN as i64,
];

/// The string literals of the programs here.
pub const LITS: [&[u8]; 3] = [b"ab", b"abc", b""];

pub fn seq(a: Stm, b: Stm) -> Stm {
    Stm::Seq(Box::new(a), Box::new(b))
}

pub fn bin(op: BinOp, a: Exp, b: Exp) -> Exp {
    Exp::BinOp(op, Box::new(a), Box::new(b))
}

pub fn args(xs: Vec<Arg>) -> Args {
    xs.into_iter()
        .rev()
        .fold(Args::Nil, |r, x| Args::Cons(x, Box::new(r)))
}

/// `if c then a`.
pub fn when(c: Exp, a: Stm) -> Stm {
    Stm::If(c, Box::new(a), Box::new(Stm::Nop))
}

/// Put the string literals in both memories.
pub fn put_literals(st: &mut State, m: Mode) {
    for (k, s) in LITS.iter().enumerate() {
        st.strs.insert(literal(k as u32), s.to_vec());
        st.bytes.insert(literal(k as u32), layout_str(s, m));
    }
}

/// Put blocks `objs` in both memories, laid out for LLVM.
pub fn put_blocks(st: &mut State, objs: Vec<Obj>, m: Mode) {
    for (j, o) in objs.into_iter().enumerate() {
        let b = block_addr(j as u64);
        st.bytes.insert(b, layout(&o, m));
        st.mem.insert(b, o);
    }
}

// ----- integers and pointers ------------------------------------------------

/// `nil`, a pointer temporary or one of three string literals.
pub fn gen_pexp(r: &mut Rng) -> PExp {
    match r.below(3) {
        0 => PExp::Nil,
        1 => PExp::Temp(r.below(4) as u32),
        _ => PExp::Str(r.below(3) as u32),
    }
}

pub fn gen_exp(r: &mut Rng, depth: u32) -> Exp {
    match if depth == 0 { r.below(3) } else { r.below(5) } {
        0 => Exp::Const(VALUES[r.below(9) as usize]),
        1 => Exp::Temp(r.below(4) as u32),
        2 => Exp::PtrEq(Box::new(gen_pexp(r)), Box::new(gen_pexp(r))),
        // division by -1 and by 0, often
        3 => Exp::BinOp(
            BinOp::Div,
            Box::new(gen_exp(r, depth - 1)),
            Box::new(Exp::Const([-1, 0, 1][r.below(3) as usize])),
        ),
        _ => Exp::BinOp(
            OPS[r.below(8) as usize],
            Box::new(gen_exp(r, depth - 1)),
            Box::new(gen_exp(r, depth - 1)),
        ),
    }
}

pub fn gen_stm(r: &mut Rng, depth: u32) -> Stm {
    match if depth == 0 { r.below(3) } else { r.below(4) } {
        0 => Stm::Move(r.below(4) as u32, gen_exp(r, 3)),
        1 => Stm::Nop,
        2 => Stm::PMove(r.below(4) as u32, gen_pexp(r)),
        _ => Stm::Seq(
            Box::new(gen_stm(r, depth - 1)),
            Box::new(gen_stm(r, depth - 1)),
        ),
    }
}

/// A start state: integer temporaries 0 to 3 hold random values, pointer
/// temporaries 0 to 3 `nil` or a string literal.
pub fn gen_init(r: &mut Rng, m: Mode) -> State {
    let mut init = State::default();
    put_literals(&mut init, m);
    for t in 0..4 {
        init.regs.insert(t, VALUES[r.below(9) as usize]);
        let p = [0, literal(0), literal(1)][r.below(3) as usize];
        init.ptrs.insert(t, p);
    }
    init
}

// ----- memory ---------------------------------------------------------------

/// The types of the memory programs: record type 0 `{int, int, 0}` (a
/// list), array type 1 of `int` and array type 2 of records.  Pointer
/// temporaries 0 and 1 are records, 2 an array of `int`, 3 an array of
/// records.
pub fn heap_cert() -> Cert {
    Cert {
        shapes: vec![
            Shape::Record(vec![Ty::Int, Ty::Int, Ty::Ref(0)]),
            Shape::Array(Ty::Int),
            Shape::Array(Ty::Ref(0)),
        ],
        funs: vec![],
        main: vec![Ty::Ref(0), Ty::Ref(0), Ty::Ref(1), Ty::Ref(2)],
    }
}

/// A start state with a heap of the types of `heap_cert`: records in
/// blocks 0 to 2, an array of integers in block 3 and one of records in
/// block 4, of random lengths and contents.  The pointer temporaries point
/// to blocks of their types, or are `nil`.
pub fn gen_heap_init(r: &mut Rng, m: Mode) -> State {
    let mut st = gen_init(r, m);
    let rec = |r: &mut Rng| {
        if r.below(3) == 0 {
            0
        } else {
            block_addr(r.below(3))
        }
    };
    let int = |r: &mut Rng| wrap(VALUES[r.below(9) as usize] as i128, m) as i64;
    let mut objs = Vec::new();
    for _ in 0..3 {
        let words = vec![V::I(int(r)), V::I(int(r)), V::P(rec(r))];
        objs.push(Obj {
            array: false,
            words,
        });
    }
    let n = r.below(4);
    let words = (0..n).map(|_| V::I(int(r))).collect();
    objs.push(Obj { array: true, words });
    let n = r.below(3);
    let words = (0..n).map(|_| V::P(rec(r))).collect();
    objs.push(Obj { array: true, words });
    put_blocks(&mut st, objs, m);
    for (x, b) in [(0, rec(r)), (1, rec(r)), (2, 3), (3, 4)] {
        let p = if x < 2 {
            b
        } else if r.below(5) == 0 {
            0
        } else {
            block_addr(b)
        };
        st.ptrs.insert(x, p);
    }
    st
}

/// An index: mostly near the bounds of a small array, sometimes a random
/// temporary.
pub fn gen_index(r: &mut Rng) -> Exp {
    match r.below(4) {
        0 => Exp::Temp(r.below(4) as u32),
        _ => Exp::Const(r.below(5) as i64 - 1),
    }
}

/// A pointer to a record.
pub fn gen_rec(r: &mut Rng, depth: u32) -> PExp {
    match if depth == 0 { 0 } else { r.below(4) } {
        0 | 1 => PExp::Temp(r.below(2) as u32),
        2 => PExp::Load(Box::new(Addr::Field(gen_rec(r, depth - 1), 2))),
        _ => PExp::Load(Box::new(Addr::Elem(PExp::Temp(3), gen_index(r)))),
    }
}

/// A pointer to a record, or `nil`.
pub fn gen_rec_or_nil(r: &mut Rng, depth: u32) -> PExp {
    if r.below(4) == 0 {
        PExp::Nil
    } else {
        gen_rec(r, depth)
    }
}

/// An integer expression that reads memory.
pub fn gen_mexp(r: &mut Rng, depth: u32) -> Exp {
    match if depth == 0 { r.below(2) } else { r.below(6) } {
        0 => Exp::Const(VALUES[r.below(9) as usize]),
        1 => Exp::Temp(r.below(4) as u32),
        2 => {
            let k = r.below(2) as u32;
            Exp::Load(Box::new(Addr::Field(gen_rec(r, 1), k)))
        }
        3 => Exp::Load(Box::new(Addr::Elem(PExp::Temp(2), gen_index(r)))),
        // `nil = nil` is not well-typed: the right one is a record
        4 => {
            Exp::PtrEq(Box::new(gen_rec_or_nil(r, 1)), Box::new(gen_rec(r, 1)))
        }
        _ => Exp::BinOp(
            OPS[r.below(8) as usize],
            Box::new(gen_mexp(r, depth - 1)),
            Box::new(gen_mexp(r, depth - 1)),
        ),
    }
}

/// A straight-line statement that reads and writes memory.
pub fn gen_mstm(r: &mut Rng, depth: u32) -> Stm {
    match if depth == 0 { r.below(6) } else { r.below(8) } {
        0 => Stm::Move(r.below(4) as u32, gen_mexp(r, 2)),
        1 => Stm::PMove(r.below(2) as u32, gen_rec_or_nil(r, 1)),
        2 => {
            let a = Addr::Field(gen_rec(r, 1), r.below(2) as u32);
            Stm::Store(a, Arg::Int(gen_mexp(r, 1)))
        }
        3 => {
            let a = Addr::Field(gen_rec(r, 1), 2);
            Stm::Store(a, Arg::Ptr(gen_rec_or_nil(r, 1)))
        }
        4 => {
            let a = Addr::Elem(PExp::Temp(2), gen_index(r));
            Stm::Store(a, Arg::Int(gen_mexp(r, 1)))
        }
        5 => {
            let a = Addr::Elem(PExp::Temp(3), gen_index(r));
            Stm::Store(a, Arg::Ptr(gen_rec_or_nil(r, 1)))
        }
        _ => seq(gen_mstm(r, depth - 1), gen_mstm(r, depth - 1)),
    }
}

/// A statement that creates a record or an array of the types of
/// `heap_cert`, or reads and writes memory.  Lengths are small, negative,
/// or large enough to run out of a small cap.
pub fn gen_astm(r: &mut Rng, depth: u32) -> Stm {
    let len =
        |r: &mut Rng| Exp::Const([-1, 0, 1, 2, 3, 1000][r.below(6) as usize]);
    let alloc = |d: u32, k: Alloc, a: Vec<Arg>| {
        Stm::RtCall(Some(Dst::Ptr(d)), Rt::Alloc(k), args(a))
    };
    match if depth == 0 { r.below(5) } else { r.below(7) } {
        0 => {
            let a = vec![
                Arg::Int(gen_mexp(r, 1)),
                Arg::Int(gen_mexp(r, 1)),
                Arg::Ptr(gen_rec_or_nil(r, 1)),
            ];
            alloc(r.below(2) as u32, Alloc::Record, a)
        }
        1 => {
            let a = vec![Arg::Int(len(r)), Arg::Int(gen_mexp(r, 1))];
            alloc(2, Alloc::Array, a)
        }
        2 => {
            let a = vec![Arg::Int(len(r)), Arg::Ptr(gen_rec_or_nil(r, 1))];
            alloc(3, Alloc::ArrayPtr, a)
        }
        3 | 4 => gen_mstm(r, 0),
        _ => seq(gen_astm(r, depth - 1), gen_astm(r, depth - 1)),
    }
}

// ----- calls of the runtime -------------------------------------------------

/// The types of the programs that call the runtime: pointer temporaries 0
/// to 3 are strings.
pub fn str_cert() -> Cert {
    Cert {
        shapes: vec![],
        funs: vec![],
        main: vec![Ty::Str; 4],
    }
}

/// A string: a string temporary or a literal.
pub fn gen_str(r: &mut Rng) -> PExp {
    if r.below(2) == 0 {
        PExp::Temp(r.below(4) as u32)
    } else {
        PExp::Str(r.below(3) as u32)
    }
}

/// A small integer, near the ranges the runtime checks, one computed in a
/// scratch register, or a division by zero.
pub fn gen_small(r: &mut Rng) -> Exp {
    let c = Exp::Const;
    match r.below(7) {
        0 => Exp::Temp(r.below(4) as u32),
        1 => bin(BinOp::Div, c(1), c(0)),
        2 => c([65, 255, 256, -1][r.below(4) as usize]),
        3 => bin(BinOp::Add, Exp::Temp(r.below(4) as u32), c(1)),
        _ => c(r.below(4) as i64),
    }
}

/// A call of a `Sys` or `Lib` function; its result, if any, goes to a
/// temporary or is dropped.
pub fn gen_call(r: &mut Rng) -> Stm {
    let s = |r: &mut Rng| Arg::Ptr(gen_str(r));
    let i = |r: &mut Rng| Arg::Int(gen_small(r));
    let t = |r: &mut Rng| {
        let k = r.below(5) as u32;
        (k < 4).then_some(Dst::Int(k))
    };
    let x = |r: &mut Rng| {
        let k = r.below(5) as u32;
        (k < 4).then_some(Dst::Ptr(k))
    };
    let (d, f, a) = match r.below(23) {
        0..=3 => (None, Rt::Sys(Sys::Print), vec![s(r)]),
        4 => (None, Rt::Sys(Sys::Flush), vec![]),
        5 | 6 => (x(r), Rt::Sys(Sys::Getchar), vec![]),
        7 => (None, Rt::Sys(Sys::Exit), vec![i(r)]),
        8 | 9 => (t(r), Rt::Lib(Lib::Ord), vec![s(r)]),
        10 | 11 => (x(r), Rt::Lib(Lib::Chr), vec![i(r)]),
        12 => (t(r), Rt::Lib(Lib::Size), vec![s(r)]),
        13 | 14 => (x(r), Rt::Lib(Lib::Substring), vec![s(r), i(r), i(r)]),
        15 | 16 => (x(r), Rt::Lib(Lib::Concat), vec![s(r), s(r)]),
        17 => (t(r), Rt::Lib(Lib::Not), vec![i(r)]),
        18 | 19 => (t(r), Rt::Lib(Lib::StringEq), vec![s(r), s(r)]),
        _ => (t(r), Rt::Lib(Lib::StringCmp), vec![s(r), s(r)]),
    };
    Stm::RtCall(d, f, args(a))
}

/// Straight-line code with calls of the runtime.
pub fn gen_cstm(r: &mut Rng, depth: u32) -> Stm {
    match if depth == 0 { r.below(4) } else { r.below(6) } {
        0 | 1 => gen_call(r),
        2 => Stm::Move(r.below(4) as u32, gen_small(r)),
        3 => Stm::PMove(r.below(4) as u32, gen_str(r)),
        _ => seq(gen_cstm(r, depth - 1), gen_cstm(r, depth - 1)),
    }
}

/// A start state for calls: small integers, strings that are literals or
/// `nil`, a short input, and often a cap on the runtime's memory.
pub fn gen_str_init(r: &mut Rng, m: Mode) -> State {
    let mut st = State::default();
    put_literals(&mut st, m);
    for t in 0..4 {
        st.regs.insert(t, r.below(4) as i64);
        let p = [0, literal(0), literal(1), literal(2)][r.below(4) as usize];
        st.ptrs.insert(t, p);
    }
    st.input = (0..r.below(3))
        .map(|_| b"xy"[r.below(2) as usize])
        .collect();
    if r.below(2) == 0 {
        st.room = r.below(40);
    }
    st
}

// ----- control flow ---------------------------------------------------------

/// A call in a loop: output, a string that grows, its size, or input.
pub fn gen_flow_call(r: &mut Rng) -> Stm {
    let x = r.below(4) as u32;
    let s = |p: PExp| Arg::Ptr(p);
    let (d, f, a) = match r.below(4) {
        0 => (None, Rt::Sys(Sys::Print), vec![s(PExp::Temp(x))]),
        1 => {
            let a = vec![s(PExp::Temp(x)), s(PExp::Str(1))];
            (Some(Dst::Ptr(x)), Rt::Lib(Lib::Concat), a)
        }
        2 => {
            let t = Some(Dst::Int(r.below(4) as u32));
            (t, Rt::Lib(Lib::Size), vec![s(PExp::Temp(x))])
        }
        _ => (Some(Dst::Ptr(x)), Rt::Sys(Sys::Getchar), vec![]),
    };
    Stm::RtCall(d, f, args(a))
}

/// A structured statement inside `loops` loops.  Loops count down a
/// temporary of their own (4 and up), so most of them end; a `break`
/// leaves at most the loops around it.
pub fn gen_flow(r: &mut Rng, depth: u32, loops: u32) -> Stm {
    let pick = if depth == 0 { r.below(2) } else { r.below(7) };
    match pick {
        0 if r.below(5) == 0 => gen_flow_call(r),
        0 if r.below(4) == 0 => Stm::PMove(r.below(4) as u32, gen_pexp(r)),
        0 => Stm::Move(r.below(4) as u32, gen_exp(r, 2)),
        1 if loops > 0 => {
            let n = r.below(loops as u64) as u32;
            Stm::If(gen_exp(r, 1), Box::new(Stm::Break(n)), Box::new(Stm::Nop))
        }
        1 => Stm::Nop,
        2 | 3 => {
            let a = gen_flow(r, depth - 1, loops);
            seq(a, gen_flow(r, depth - 1, loops))
        }
        4 => Stm::If(
            gen_exp(r, 2),
            Box::new(gen_flow(r, depth - 1, loops)),
            Box::new(gen_flow(r, depth - 1, loops)),
        ),
        5 => {
            let k = 4 + loops;
            let (t, c) = (Exp::Temp, Exp::Const);
            let step = Stm::Move(k, bin(BinOp::Sub, t(k), c(1)));
            let body = seq(gen_flow(r, depth - 1, loops + 1), step);
            let test = bin(BinOp::Lt, c(0), t(k));
            let lp = Stm::While(test, Box::new(body));
            seq(Stm::Move(k, Exp::Const(r.below(4) as i64)), lp)
        }
        // a loop that only a `break`, a fault or the fuel ends
        _ => {
            let body = gen_flow(r, depth - 1, loops + 1);
            Stm::While(Exp::Const(1), Box::new(body))
        }
    }
}

// ----- calls of Tiger functions ---------------------------------------------

/// An integer expression of temporaries 0 to 3, without `PtrEq` (which
/// strings do not have).
pub fn gen_iexp(r: &mut Rng, depth: u32) -> Exp {
    match if depth == 0 { r.below(2) } else { r.below(4) } {
        0 => Exp::Const(VALUES[r.below(9) as usize]),
        1 => Exp::Temp(r.below(4) as u32),
        // division by -1 and by 0, often
        2 => {
            let d = Exp::Const([-1, 0, 1][r.below(3) as usize]);
            bin(BinOp::Div, gen_iexp(r, depth - 1), d)
        }
        _ => {
            let op = OPS[r.below(8) as usize];
            bin(op, gen_iexp(r, depth - 1), gen_iexp(r, depth - 1))
        }
    }
}

/// A well-typed statement of a function of `nf`, or of the main
/// statement: as `gen_flow`, with calls.  Every function takes two
/// integers and a string (temporaries 0 and 1, pointer temporary 0); the
/// even ones return an integer, the odd ones a string.  Temporary 0
/// counts down: a call passes `t0 - 1` and is made only when `0 < t0`,
/// and nothing else assigns temporary 0, so every chain of calls ends.
pub fn gen_fflow(r: &mut Rng, depth: u32, loops: u32, nf: u32) -> Stm {
    use BinOp::*;
    let (t, c) = (Exp::Temp, Exp::Const);
    let pick = if depth == 0 { r.below(3) } else { r.below(9) };
    match pick {
        0 => {
            let k = r.below(nf as u64) as u32;
            let d = match (k % 2, r.below(3)) {
                (_, 0) => None,
                (0, _) => Some(Dst::Int(1 + r.below(3) as u32)),
                _ => Some(Dst::Ptr(r.below(4) as u32)),
            };
            let a = vec![
                Arg::Int(bin(Sub, t(0), c(1))),
                Arg::Int(gen_iexp(r, 1)),
                Arg::Ptr(gen_str(r)),
            ];
            when(bin(Lt, c(0), t(0)), Stm::Call(d, k, args(a)))
        }
        1 if r.below(3) == 0 => {
            // output, or a string that grows
            let x = r.below(4) as u32;
            let p = Arg::Ptr(PExp::Temp(x));
            if r.below(2) == 0 {
                Stm::RtCall(None, Rt::Sys(Sys::Print), args(vec![p]))
            } else {
                let a = args(vec![p, Arg::Ptr(PExp::Str(1))]);
                Stm::RtCall(Some(Dst::Ptr(x)), Rt::Lib(Lib::Concat), a)
            }
        }
        1 => Stm::PMove(r.below(4) as u32, gen_str(r)),
        2 => Stm::Move(1 + r.below(3) as u32, gen_iexp(r, 2)),
        3 if loops > 0 => {
            let n = r.below(loops as u64) as u32;
            when(gen_iexp(r, 1), Stm::Break(n))
        }
        3 | 4 => {
            let a = gen_fflow(r, depth - 1, loops, nf);
            seq(a, gen_fflow(r, depth - 1, loops, nf))
        }
        5 => Stm::If(
            gen_iexp(r, 2),
            Box::new(gen_fflow(r, depth - 1, loops, nf)),
            Box::new(gen_fflow(r, depth - 1, loops, nf)),
        ),
        6 | 7 => {
            let k = 4 + loops;
            let step = Stm::Move(k, bin(Sub, t(k), c(1)));
            let body = seq(gen_fflow(r, depth - 1, loops + 1, nf), step);
            let lp = Stm::While(bin(Lt, c(0), t(k)), Box::new(body));
            seq(Stm::Move(k, c(r.below(4) as i64)), lp)
        }
        // a loop that only a `break`, a fault or the fuel ends
        _ => {
            let body = gen_fflow(r, depth - 1, loops + 1, nf);
            Stm::While(c(1), Box::new(body))
        }
    }
}

/// A program of one to three functions, and its certificate: pointer
/// temporaries 0 to 3 are strings.
pub fn gen_fprog(r: &mut Rng) -> (Prog, Cert) {
    let nf = 1 + r.below(3) as u32;
    let funs = (0..nf)
        .map(|k| Fun {
            params: vec![Dst::Int(0), Dst::Int(1), Dst::Ptr(0)],
            body: gen_fflow(r, 3, 0, nf),
            result: if k % 2 == 0 {
                Arg::Int(gen_iexp(r, 2))
            } else {
                Arg::Ptr(gen_str(r))
            },
        })
        .collect();
    let tys = |k: u32| FunTys {
        params: vec![Ty::Int, Ty::Int, Ty::Str],
        ptrs: vec![Ty::Str; 4],
        result: if k.is_multiple_of(2) {
            Ty::Int
        } else {
            Ty::Str
        },
    };
    let cert = Cert {
        shapes: vec![],
        funs: (0..nf).map(tys).collect(),
        main: vec![Ty::Str; 4],
    };
    let strs = LITS.iter().map(|s| s.to_vec()).collect();
    let main = gen_fflow(r, 4, 0, nf);
    (Prog { strs, funs, main }, cert)
}

// ----- whole programs -------------------------------------------------------

/// A random program as lowering would give it: `gen_fprog` with the main
/// statement first setting the depth of calls (temporary 0).
pub fn gen_source(r: &mut Rng) -> (Prog, Cert) {
    let (p, cert) = gen_fprog(r);
    let depth = Stm::Move(0, Exp::Const(1 + r.below(3) as i64));
    let main = seq(depth, p.main);
    (
        Prog {
            strs: p.strs,
            funs: p.funs,
            main,
        },
        cert,
    )
}

/// Up to three passes, in any order.
pub fn gen_passes(r: &mut Rng) -> Vec<Pass> {
    (0..r.below(4))
        .map(|_| match r.below(3) {
            0 => Pass::Simplify,
            1 => Pass::FoldBranches,
            _ => Pass::Unroll {
                max_body: 4 + r.below(40),
            },
        })
        .collect()
}
