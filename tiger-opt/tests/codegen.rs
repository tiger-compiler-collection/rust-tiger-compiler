//! Executable checks of code generation.  The generated code runs on the
//! interpreter of LIR in `tiger-testkit`, written from the LLVM Language
//! Reference, and each test compares the result with its interpreter of
//! the IR.  The two use one runtime, written from `RUNTIME_SPEC.md`.

use std::collections::HashMap;
use tiger_opt::cfg::{compile_body, compile_funs};
use tiger_opt::codegen::compile_block;
use tiger_opt::compile::{LProg, compile};
use tiger_opt::ir::{
    Addr, Alloc, Arg, Args, BinOp, Dst, Exp, Fun, Lib, PExp, Prog, Rt, Stm, Sys,
};
use tiger_opt::lir::{BasicBlock, LFun};
use tiger_opt::pipeline::Pass;
use tiger_opt::sem::{Fault, Mode, Overflow};
use tiger_opt::shape::{Cert, Shape, Ty, check_shapes, check_stm};
use tiger_testkit::ir::{IrEnd, exec, returns, run_ir};
use tiger_testkit::lir::{GraphEnd, LlvmEnd, run_graph, run_llvm, run_lprog};
use tiger_testkit::random::*;
use tiger_testkit::runtime::Stop;
use tiger_testkit::state::{
    Event, Obj, State, V, bits, block_addr, layout, layout_str, literal, read,
    read_ptr, start, word_size,
};

// ----- straight-line code ----------------------------------------------------

#[test]
fn min_div_minus_one_never_reaches_sdiv() {
    for m in MODES {
        let min = if bits(m) == 32 {
            i32::MIN as i64
        } else {
            i64::MIN
        };
        let s = Stm::Move(
            0,
            Exp::BinOp(
                BinOp::Div,
                Box::new(Exp::Temp(1)),
                Box::new(Exp::Const(-1)),
            ),
        );
        let block = compile_block(&s, m).unwrap();
        let mut st = State::default();
        st.regs.insert(1, min);
        let got = run_llvm(&block.instrs, &mut st, m);
        match m.overflow {
            Overflow::Wrap => {
                assert_eq!(got, Ok(()));
                assert_eq!(read(&st, 0, m), min as i128);
            }
            Overflow::Trap => {
                assert_eq!(got, Err(LlvmEnd::Fault(Fault::Overflow)))
            }
        }
    }
}

#[test]
fn random_blocks_match_the_ir() {
    let mut r = Rng(0x0dd_c0de_5eed_0001);
    let (mut ok, mut faults) = (0, 0);
    for _ in 0..5000 {
        let m = MODES[r.below(4) as usize];
        let s = gen_stm(&mut r, 3);
        let block = compile_block(&s, m).expect("registers");
        for _ in 0..3 {
            let init = gen_init(&mut r, m);
            let mut ir = init.clone();
            let mut ll = init.clone();
            let want = exec(&s, &mut ir, m);
            let got = run_llvm(&block.instrs, &mut ll, m);
            match want {
                Ok(()) => {
                    ok += 1;
                    assert_eq!(got, Ok(()), "{m:?} {s:?}");
                    // the program's temporaries agree
                    for t in 0..block.base {
                        assert_eq!(
                            read(&ir, t, m),
                            read(&ll, t, m),
                            "{m:?} {s:?}"
                        );
                        assert_eq!(
                            read_ptr(&ir, t),
                            read_ptr(&ll, t),
                            "{m:?} {s:?}"
                        );
                    }
                }
                Err(e) => {
                    faults += 1;
                    assert_eq!(got, Err(LlvmEnd::from(e)), "{m:?} {s:?}");
                }
            }
        }
    }
    assert!(ok > 3000 && faults > 1000, "{ok} ok, {faults} faults");
}

#[test]
fn pointers_are_moved_and_compared() {
    // x0 := "s0"; x1 := x0; x2 := nil;
    // t0 := x1 = "s0"; t1 := x1 = x2; t2 := nil = x2; t3 := "s0" = "s1"
    let (x, lit) = (PExp::Temp, PExp::Str);
    let eq = |a: PExp, b: PExp| Exp::PtrEq(Box::new(a), Box::new(b));
    let prog = [
        Stm::PMove(0, lit(0)),
        Stm::PMove(1, x(0)),
        Stm::PMove(2, PExp::Nil),
        Stm::Move(0, eq(x(1), lit(0))),
        Stm::Move(1, eq(x(1), x(2))),
        Stm::Move(2, eq(PExp::Nil, x(2))),
        Stm::Move(3, eq(lit(0), lit(1))),
    ]
    .into_iter()
    .reduce(seq)
    .unwrap();
    for m in MODES {
        let block = compile_block(&prog, m).expect("compiles");
        let mut st = State::default();
        st.ptrs.insert(2, literal(1));
        assert_eq!(run_llvm(&block.instrs, &mut st, m), Ok(()));
        let ts: Vec<i128> = (0..4).map(|t| read(&st, t, m)).collect();
        assert_eq!(ts, [1, 0, 1, 0]);
        assert_eq!((read_ptr(&st, 1), read_ptr(&st, 2)), (literal(0), 0));
    }
}

// ----- memory ----------------------------------------------------------------

/// The IR's memory, laid out, is LLVM's, and the runtime allocates next
/// at the same block.  An empty record takes a word in LLVM.
fn same_heap(ir: &State, ll: &State, m: Mode) -> bool {
    let same = |b: &u64, o: &Obj| {
        let want = layout(o, m);
        if want.is_empty() {
            ll.bytes[b].len() == word_size(m)
        } else {
            ll.bytes[b] == want
        }
    };
    ir.next == ll.next
        && ir.mem.iter().all(|(b, o)| same(b, o))
        && ir.strs.iter().all(|(b, s)| ll.bytes[b] == layout_str(s, m))
}

#[test]
fn random_memory_blocks_match_the_ir() {
    let mut r = Rng(0x3e3_0123_5eed_0001);
    let cert = heap_cert();
    let (mut ok, mut faults) = (0, 0);
    let mut seen = std::collections::HashSet::new();
    for _ in 0..3000 {
        let m = MODES[r.below(4) as usize];
        let s = gen_mstm(&mut r, 3);
        // the theorem is about well-typed programs
        assert!(check_stm(&s, &cert, 3, &cert.main), "{s:?}");
        let block = compile_block(&s, m).expect("compiles");
        for _ in 0..3 {
            let init = gen_heap_init(&mut r, m);
            let (mut ir, mut ll) = (init.clone(), init.clone());
            let want = exec(&s, &mut ir, m);
            let got = run_llvm(&block.instrs, &mut ll, m);
            match want {
                Ok(()) => {
                    ok += 1;
                    assert_eq!(got, Ok(()), "{m:?} {s:?}");
                    for t in 0..block.base {
                        assert_eq!(read(&ir, t, m), read(&ll, t, m), "{s:?}");
                        assert_eq!(read_ptr(&ir, t), read_ptr(&ll, t), "{s:?}");
                    }
                    assert!(same_heap(&ir, &ll, m), "{m:?} {s:?}");
                }
                Err(e) => {
                    faults += 1;
                    let Stop::Fault(f) = e else {
                        unreachable!("no exit here")
                    };
                    seen.insert(format!("{f:?}"));
                    assert_eq!(got, Err(LlvmEnd::Fault(f)), "{m:?} {s:?}");
                }
            }
        }
    }
    assert!(ok > 2000 && faults > 1000, "{ok} ok, {faults} faults");
    for f in ["Nil", "Bounds"] {
        assert!(seen.contains(f), "no {f} fault: {seen:?}");
    }
}

#[test]
fn memory_faults_come_in_the_ir_order() {
    use BinOp::*;
    let (t, c, x) = (Exp::Temp, Exp::Const, PExp::Temp);
    let elem = |p: PExp, i: Exp| Addr::Elem(p, i);
    let ld = |a: Addr| Exp::Load(Box::new(a));
    let div0 = || bin(Div, c(1), c(0));
    // x0.f2
    let next = || PExp::Load(Box::new(Addr::Field(x(0), 2)));
    let cases = [
        // element 1 of x2 = [7, 8]
        (Stm::Move(0, ld(elem(x(2), c(1)))), Ok(8)),
        (Stm::Move(0, ld(elem(x(2), c(2)))), Err(Fault::Bounds)),
        (Stm::Move(0, ld(elem(x(2), c(-1)))), Err(Fault::Bounds)),
        // x1 is nil
        (Stm::Move(0, ld(Addr::Field(x(1), 0))), Err(Fault::Nil)),
        // x3 is nil: the index first, then the nil check
        (
            Stm::PMove(0, PExp::Load(Box::new(elem(x(3), div0())))),
            Err(Fault::DivByZero),
        ),
        (
            Stm::PMove(0, PExp::Load(Box::new(elem(x(3), c(0))))),
            Err(Fault::Nil),
        ),
        // the place before the value
        (
            Stm::Store(elem(x(2), c(5)), Arg::Int(div0())),
            Err(Fault::Bounds),
        ),
        (
            Stm::Store(elem(x(2), c(0)), Arg::Int(div0())),
            Err(Fault::DivByZero),
        ),
        // a store, then a load of the same place
        (
            seq(
                Stm::Store(elem(x(2), c(0)), Arg::Int(c(42))),
                Stm::Move(0, ld(elem(x(2), t(1)))),
            ),
            Ok(42),
        ),
        // x0.f2 := x0;  t0 := x0.f2.f1
        (
            seq(
                Stm::Store(Addr::Field(x(0), 2), Arg::Ptr(x(0))),
                Stm::Move(0, ld(Addr::Field(next(), 1))),
            ),
            Ok(20),
        ),
    ];
    let cert = heap_cert();
    for (s, want) in cases {
        assert!(check_stm(&s, &cert, 0, &cert.main), "{s:?}");
        for m in MODES {
            let mut st = State::default();
            let rec = Obj {
                array: false,
                words: vec![V::I(10), V::I(20), V::P(0)],
            };
            let arr = Obj {
                array: true,
                words: vec![V::I(7), V::I(8)],
            };
            put_blocks(&mut st, vec![rec, arr], m);
            st.ptrs.insert(0, block_addr(0));
            st.ptrs.insert(2, block_addr(1));
            let mut ir = st.clone();
            let block = compile_block(&s, m).expect("compiles");
            let got = run_llvm(&block.instrs, &mut st, m);
            let want_ir = want.map(|_| ()).map_err(Stop::Fault);
            assert_eq!(exec(&s, &mut ir, m), want_ir, "{s:?}");
            match want {
                Ok(v) => {
                    assert_eq!(got, Ok(()), "{m:?} {s:?}");
                    assert_eq!(read(&st, 0, m), v, "{m:?} {s:?}");
                    assert!(same_heap(&ir, &st, m), "{m:?} {s:?}");
                }
                Err(f) => assert_eq!(got, Err(LlvmEnd::Fault(f)), "{s:?}"),
            }
        }
    }
}

// ----- creating records and arrays -------------------------------------------

#[test]
fn random_allocations_match_the_ir() {
    let mut r = Rng(0xa11_0c8e_5eed_0001);
    let cert = heap_cert();
    let mut seen: HashMap<String, u32> = HashMap::new();
    for _ in 0..3000 {
        let m = MODES[r.below(4) as usize];
        let s = gen_astm(&mut r, 3);
        // the theorem is about well-typed programs
        assert!(check_stm(&s, &cert, 3, &cert.main), "{s:?}");
        let block = compile_block(&s, m).expect("compiles");
        for _ in 0..3 {
            let mut init = gen_heap_init(&mut r, m);
            if r.below(3) == 0 {
                init.room = r.below(300);
            }
            let (mut ir, mut ll) = (init.clone(), init.clone());
            let want = exec(&s, &mut ir, m);
            let got = run_llvm(&block.instrs, &mut ll, m);
            let what = match (&want, &got) {
                // only under a cap
                (_, Err(LlvmEnd::OutOfMemory)) => {
                    assert!(init.room < u64::MAX, "{m:?} {s:?}");
                    "OutOfMemory".to_string()
                }
                (Ok(()), _) => "Ok".to_string(),
                (Err(Stop::Fault(f)), _) => format!("{f:?}"),
                (Err(Stop::Exit(_)), _) => "Exit".to_string(),
            };
            *seen.entry(what.clone()).or_default() += 1;
            if what == "OutOfMemory" {
                continue;
            }
            assert!(same_stop(&want, &got), "{m:?} {s:?} {want:?} {got:?}");
            if want.is_ok() {
                for t in 0..block.base {
                    assert_eq!(read(&ir, t, m), read(&ll, t, m), "{s:?}");
                    assert_eq!(read_ptr(&ir, t), read_ptr(&ll, t), "{s:?}");
                }
                assert!(same_heap(&ir, &ll, m), "{m:?} {s:?}");
            }
        }
    }
    let want = ["Ok", "OutOfMemory", "NegativeSize", "Nil", "Bounds"];
    for k in want {
        assert!(seen.get(k).is_some_and(|&n| n > 20), "{k}: {seen:?}");
    }
}

#[test]
fn records_and_arrays_are_created() {
    use BinOp::*;
    let (c, x) = (Exp::Const, PExp::Temp);
    let alloc = |d: u32, k: Alloc, a: Vec<Arg>| {
        Stm::RtCall(Some(Dst::Ptr(d)), Rt::Alloc(k), args(a))
    };
    let ld = |a: Addr| Exp::Load(Box::new(a));
    let fld = |p: PExp, k: u32| Addr::Field(p, k);
    let elem = |p: PExp, i: Exp| Addr::Elem(p, i);
    let div0 = || bin(Div, c(1), c(0));
    let (i, p) = (Arg::Int, Arg::Ptr);
    let cases = [
        // x0 := {11, 21, x0}: the third field is the old x0 (block 0,
        // {10, 20, nil}), not the new record;  t0 := x0.f2.f1
        (
            seq(
                alloc(0, Alloc::Record, vec![i(c(11)), i(c(21)), p(x(0))]),
                Stm::Move(0, ld(fld(PExp::Load(Box::new(fld(x(0), 2))), 1))),
            ),
            Ok(20),
        ),
        // x1 := {1, 2, nil};  t0 := x1.f1
        (
            seq(
                alloc(1, Alloc::Record, vec![i(c(1)), i(c(2)), p(PExp::Nil)]),
                Stm::Move(0, ld(fld(x(1), 1))),
            ),
            Ok(2),
        ),
        // the fields first, left to right, then the record
        (
            alloc(1, Alloc::Record, vec![i(div0()), i(c(2)), p(PExp::Nil)]),
            Err(Stop::Fault(Fault::DivByZero)),
        ),
        // x2 := int_array(3, 7);  t0 := x2[2]
        (
            seq(
                alloc(2, Alloc::Array, vec![i(c(3)), i(c(7))]),
                Stm::Move(0, ld(elem(x(2), c(2)))),
            ),
            Ok(7),
        ),
        (
            seq(
                alloc(2, Alloc::Array, vec![i(c(3)), i(c(7))]),
                Stm::Move(0, ld(elem(x(2), c(3)))),
            ),
            Err(Stop::Fault(Fault::Bounds)),
        ),
        // the length and the value before the check of the length
        (
            alloc(2, Alloc::Array, vec![i(c(-1)), i(c(0))]),
            Err(Stop::Fault(Fault::NegativeSize)),
        ),
        (
            alloc(2, Alloc::Array, vec![i(c(-1)), i(div0())]),
            Err(Stop::Fault(Fault::DivByZero)),
        ),
        // x3 := rec_array(2, x0);  t0 := x3[1].f1
        (
            seq(
                alloc(3, Alloc::ArrayPtr, vec![i(c(2)), p(x(0))]),
                Stm::Move(
                    0,
                    ld(fld(PExp::Load(Box::new(elem(x(3), c(1)))), 1)),
                ),
            ),
            Ok(20),
        ),
    ];
    let cert = heap_cert();
    for (s, want) in cases {
        assert!(check_stm(&s, &cert, 0, &cert.main), "{s:?}");
        for m in MODES {
            let mut st = State::default();
            let rec = Obj {
                array: false,
                words: vec![V::I(10), V::I(20), V::P(0)],
            };
            put_blocks(&mut st, vec![rec], m);
            st.ptrs.insert(0, block_addr(0));
            let mut ir = st.clone();
            let block = compile_block(&s, m).expect("compiles");
            let got = run_llvm(&block.instrs, &mut st, m);
            let want_ir = want.as_ref().map(|_| ()).map_err(|e| match e {
                Stop::Fault(f) => Stop::Fault(*f),
                Stop::Exit(c) => Stop::Exit(*c),
            });
            assert_eq!(exec(&s, &mut ir, m), want_ir, "{s:?}");
            assert!(same_stop(&want_ir, &got), "{m:?} {s:?} {got:?}");
            if let Ok(v) = want {
                assert_eq!(read(&st, 0, m), v, "{m:?} {s:?}");
                assert!(same_heap(&ir, &st, m), "{m:?} {s:?}");
                for t in 0..block.base {
                    assert_eq!(read_ptr(&ir, t), read_ptr(&st, t), "{s:?}");
                }
            }
        }
    }
}

#[test]
fn empty_records_are_distinct_and_take_a_word() {
    // type unit = {};  x0 := unit {}; x1 := unit {};
    // t0 := x0 = x1;  t1 := x0 = nil
    let cert = Cert {
        shapes: vec![Shape::Record(vec![])],
        funs: vec![],
        main: vec![Ty::Ref(0), Ty::Ref(0)],
    };
    let unit = |d: u32| {
        Stm::RtCall(Some(Dst::Ptr(d)), Rt::Alloc(Alloc::Record), Args::Nil)
    };
    let eq = |a: PExp, b: PExp| Exp::PtrEq(Box::new(a), Box::new(b));
    let (x, nil) = (PExp::Temp, PExp::Nil);
    let prog = [
        unit(0),
        unit(1),
        Stm::Move(0, eq(x(0), x(1))),
        Stm::Move(1, eq(x(0), nil)),
    ]
    .into_iter()
    .reduce(seq)
    .unwrap();
    assert!(check_stm(&prog, &cert, 0, &cert.main), "{prog:?}");
    for m in MODES {
        let block = compile_block(&prog, m).expect("compiles");
        let mut ir = State::default();
        assert_eq!(exec(&prog, &mut ir, m), Ok(()));
        // enough room for both: a word each
        let mut st = State {
            room: 2 * word_size(m) as u64,
            ..State::default()
        };
        assert_eq!(run_llvm(&block.instrs, &mut st, m), Ok(()), "{m:?}");
        assert_eq!((read(&st, 0, m), read(&st, 1, m)), (0, 0), "{m:?}");
        assert_ne!(read_ptr(&st, 0), read_ptr(&st, 1));
        assert!(same_heap(&ir, &st, m), "{m:?}");
        // room for one only
        let mut st = State {
            room: 2 * word_size(m) as u64 - 1,
            ..State::default()
        };
        let got = run_llvm(&block.instrs, &mut st, m);
        assert_eq!(got, Err(LlvmEnd::OutOfMemory), "{m:?}");
    }
}

// ----- calls of the runtime --------------------------------------------------

/// The LLVM run ends as the IR's does.
fn same_stop(ir: &Result<(), Stop>, ll: &Result<(), LlvmEnd>) -> bool {
    match (ir, ll) {
        (Ok(()), Ok(())) => true,
        (Err(Stop::Fault(a)), Err(LlvmEnd::Fault(b))) => a == b,
        (Err(Stop::Exit(a)), Err(LlvmEnd::Exit(b))) => a == b,
        _ => false,
    }
}

#[test]
fn random_calls_match_the_ir() {
    let mut r = Rng(0xca_11ed_5eed_0001);
    let cert = str_cert();
    let mut seen: HashMap<String, u32> = HashMap::new();
    for _ in 0..3000 {
        let m = MODES[r.below(4) as usize];
        let s = gen_cstm(&mut r, 3);
        // the theorem is about well-typed programs
        assert!(check_stm(&s, &cert, 3, &cert.main), "{s:?}");
        let block = compile_block(&s, m).expect("compiles");
        for _ in 0..3 {
            let init = gen_str_init(&mut r, m);
            let (mut ir, mut ll) = (init.clone(), init.clone());
            let want = exec(&s, &mut ir, m);
            let got = run_llvm(&block.instrs, &mut ll, m);
            let what = match (&want, &got) {
                // only under a cap, and with a prefix of the IR's events
                (_, Err(LlvmEnd::OutOfMemory)) => {
                    assert!(init.room < u64::MAX, "{m:?} {s:?}");
                    assert!(ir.events.starts_with(&ll.events), "{s:?}");
                    "OutOfMemory".to_string()
                }
                (Ok(()), _) => "Ok".to_string(),
                (Err(Stop::Fault(f)), _) => format!("{f:?}"),
                (Err(Stop::Exit(_)), _) => "Exit".to_string(),
            };
            *seen.entry(what.clone()).or_default() += 1;
            if what == "OutOfMemory" {
                continue;
            }
            // the same end, in the same world
            assert!(same_stop(&want, &got), "{m:?} {s:?} {want:?} {got:?}");
            assert_eq!(ir.events, ll.events, "{m:?} {s:?}");
            assert_eq!(ir.input, ll.input, "{m:?} {s:?}");
            if want.is_ok() {
                for t in 0..block.base {
                    assert_eq!(read(&ir, t, m), read(&ll, t, m), "{s:?}");
                    assert_eq!(read_ptr(&ir, t), read_ptr(&ll, t), "{s:?}");
                }
                assert!(same_heap(&ir, &ll, m), "{m:?} {s:?}");
            }
        }
    }
    let want = [
        "Ok",
        "Exit",
        "OutOfMemory",
        "ChrRange",
        "SubstringRange",
        "DivByZero",
    ];
    for k in want {
        assert!(seen.get(k).is_some_and(|&n| n > 20), "{k}: {seen:?}");
    }
}

#[test]
fn runtime_calls_in_order() {
    use BinOp::*;
    let (c, x, lit) = (Exp::Const, PExp::Temp, PExp::Str);
    let call = |d: Option<Dst>, f: Rt, a: Vec<Arg>| Stm::RtCall(d, f, args(a));
    let (s, i) = (Arg::Ptr, Arg::Int);
    let (pt, it) = (|k| Some(Dst::Ptr(k)), |k| Some(Dst::Int(k)));
    let print = |p: PExp| call(None, Rt::Sys(Sys::Print), vec![s(p)]);
    let out = |b: &[u8]| Event::Out(b.to_vec());
    let cases = [
        // print "ab"; x0 := "ab" ^ "abc"; print x0; t0 := size(x0)
        (
            [
                print(lit(0)),
                call(pt(0), Rt::Lib(Lib::Concat), vec![s(lit(0)), s(lit(1))]),
                print(x(0)),
                call(it(0), Rt::Lib(Lib::Size), vec![s(x(0))]),
            ]
            .into_iter()
            .reduce(seq)
            .unwrap(),
            Ok(5),
            vec![out(b"ab"), out(b"ababc")],
        ),
        // the output before a fault and before an exit stays
        (
            seq(
                print(lit(0)),
                call(pt(0), Rt::Lib(Lib::Chr), vec![i(c(256))]),
            ),
            Err(Stop::Fault(Fault::ChrRange)),
            vec![out(b"ab")],
        ),
        (
            [
                print(lit(1)),
                call(None, Rt::Sys(Sys::Exit), vec![i(c(3))]),
                print(lit(0)),
            ]
            .into_iter()
            .reduce(seq)
            .unwrap(),
            Err(Stop::Exit(3)),
            vec![out(b"abc")],
        ),
        // the arguments first, left to right, then the runtime's check
        (
            call(
                pt(0),
                Rt::Lib(Lib::Substring),
                vec![s(lit(1)), i(bin(Div, c(1), c(0))), i(c(9))],
            ),
            Err(Stop::Fault(Fault::DivByZero)),
            vec![],
        ),
        (
            call(
                pt(0),
                Rt::Lib(Lib::Substring),
                vec![s(lit(1)), i(c(1)), i(c(9))],
            ),
            Err(Stop::Fault(Fault::SubstringRange)),
            vec![],
        ),
        // input "q": x0 := getchar(); x1 := getchar();
        // t1 := string_cmp(x0, x1); t0 := ord(x1)
        (
            [
                call(pt(0), Rt::Sys(Sys::Getchar), vec![]),
                call(pt(1), Rt::Sys(Sys::Getchar), vec![]),
                call(it(1), Rt::Lib(Lib::StringCmp), vec![s(x(0)), s(x(1))]),
                call(it(0), Rt::Lib(Lib::Ord), vec![s(x(1))]),
            ]
            .into_iter()
            .reduce(seq)
            .unwrap(),
            Ok(-1),
            vec![Event::In(Some(b'q')), Event::In(None)],
        ),
        // x3 is nil, which the runtime reads as ""
        (
            call(it(0), Rt::Lib(Lib::StringEq), vec![s(x(3)), s(lit(2))]),
            Ok(1),
            vec![],
        ),
    ];
    let cert = str_cert();
    for (prog, want, events) in cases {
        assert!(check_stm(&prog, &cert, 3, &cert.main), "{prog:?}");
        for m in MODES {
            let block = compile_block(&prog, m).expect("compiles");
            let mut st = State::default();
            put_literals(&mut st, m);
            st.input = b"q".to_vec();
            let mut ir = st.clone();
            let got = run_llvm(&block.instrs, &mut st, m);
            let want_ir = want.as_ref().map(|_| ()).map_err(|e| match e {
                Stop::Fault(f) => Stop::Fault(*f),
                Stop::Exit(c) => Stop::Exit(*c),
            });
            assert_eq!(exec(&prog, &mut ir, m), want_ir, "{prog:?}");
            assert!(same_stop(&want_ir, &got), "{m:?} {prog:?} {got:?}");
            assert_eq!(st.events, events, "{m:?} {prog:?}");
            assert_eq!(ir.events, events, "{m:?} {prog:?}");
            if let Ok(v) = want {
                assert_eq!(read(&st, 0, m), v, "{m:?} {prog:?}");
                assert!(same_heap(&ir, &st, m), "{m:?} {prog:?}");
            }
        }
    }
}

#[test]
fn the_runtime_runs_out_of_memory_after_the_output() {
    // x0 := "ab" ^ ""; print x0; x1 := x0 ^ x0, with room for x0 only
    let (x, lit) = (PExp::Temp, PExp::Str);
    let concat = |d: u32, a: PExp, b: PExp| {
        let a = args(vec![Arg::Ptr(a), Arg::Ptr(b)]);
        Stm::RtCall(Some(Dst::Ptr(d)), Rt::Lib(Lib::Concat), a)
    };
    let print = Stm::RtCall(
        None,
        Rt::Sys(Sys::Print),
        args(vec![Arg::Ptr(PExp::Temp(0))]),
    );
    let prog =
        seq(concat(0, lit(0), lit(2)), seq(print, concat(1, x(0), x(0))));
    for m in MODES {
        let block = compile_block(&prog, m).expect("compiles");
        let mut st = State::default();
        put_literals(&mut st, m);
        let mut ir = st.clone();
        st.room = (word_size(m) + 2) as u64;
        let got = run_llvm(&block.instrs, &mut st, m);
        assert_eq!(got, Err(LlvmEnd::OutOfMemory), "{m:?}");
        assert_eq!(st.events, vec![Event::Out(b"ab".to_vec())], "{m:?}");
        // the IR goes on, with these events first
        assert_eq!(exec(&prog, &mut ir, m), Ok(()));
        assert!(ir.events.starts_with(&st.events));
    }
}

// ----- control flow ----------------------------------------------------------

fn same_end(ir: &IrEnd, g: &GraphEnd) -> bool {
    match (ir, g) {
        (IrEnd::Done, GraphEnd::Ret) => true,
        (IrEnd::Fault(a), GraphEnd::Fault(b)) => a == b,
        (IrEnd::Exit(a), GraphEnd::Exit(b)) => a == b,
        _ => false,
    }
}

#[test]
fn a_break_jumps_out_of_the_right_loop() {
    use BinOp::*;
    // t0 := 0;
    // while 1 do (t1 := 0;
    //             while 1 do (if t1 == 2 then Break(n); t1 := t1 + 1);
    //             if t0 == 3 then Break(0); t0 := t0 + 1)
    let t = Exp::Temp;
    let c = Exp::Const;
    let prog = |n: u32| {
        let brk = |e: Exp, n: u32| {
            Stm::If(e, Box::new(Stm::Break(n)), Box::new(Stm::Nop))
        };
        let inc = |k: u32| Stm::Move(k, bin(Add, t(k), c(1)));
        let loop_ = |b: Stm| Stm::While(c(1), Box::new(b));
        let inner = loop_(seq(brk(bin(Eq, t(1), c(2)), n), inc(1)));
        let rest = seq(brk(bin(Eq, t(0), c(3)), 0), inc(0));
        let outer = loop_(seq(Stm::Move(1, c(0)), seq(inner, rest)));
        seq(Stm::Move(0, c(0)), outer)
    };
    for (n, want) in [(0, 3), (1, 0)] {
        let m = MODES[0];
        let g = compile_body(&prog(n), m).expect("compiles");
        let mut st = State::default();
        assert_eq!(run_graph(&[], &g.blocks, &mut st, 1000, m), GraphEnd::Ret);
        assert_eq!((read(&st, 0, m), read(&st, 1, m)), (want, 2));
    }
    // a `break` outside every loop has nowhere to go
    assert!(compile_body(&Stm::Break(0), MODES[0]).is_none());
}

#[test]
fn random_graphs_match_the_ir() {
    let mut r = Rng(0xc0f_f10e_5eed_0001);
    let (mut finished, mut faults, mut timeouts) = (0, 0, 0);
    let mut printing_timeouts = 0;
    for _ in 0..3000 {
        let m = MODES[r.below(4) as usize];
        let s = gen_flow(&mut r, 4, 0);
        let g = compile_body(&s, m).expect("compiles");
        for _ in 0..3 {
            let mut init = gen_init(&mut r, m);
            init.input = (0..r.below(4)).map(|_| r.below(256) as u8).collect();
            let agree = |a: &State, b: &State| {
                (0..g.base).all(|t| {
                    read(a, t, m) == read(b, t, m)
                        && read_ptr(a, t) == read_ptr(b, t)
                })
            };
            for fuel in [0, 1, 3, 10, 40] {
                let (mut ir, mut ll) = (init.clone(), init.clone());
                let want = run_ir(&s, &mut ir, fuel, &[], m);
                let got = run_graph(&[], &g.blocks, &mut ll, fuel, m);
                // never undefined; what the graph does with this fuel, the
                // IR does with it too; and when the IR runs out of fuel, so
                // does the graph
                assert!(!matches!(got, GraphEnd::Undefined(_)), "{m:?} {s:?}");
                if got != GraphEnd::Timeout {
                    let ok = same_end(&want, &got);
                    assert!(ok, "{m:?} {s:?} {want:?} {got:?}");
                    assert_eq!(ir.events, ll.events, "{m:?} {s:?}");
                    if got == GraphEnd::Ret {
                        assert!(agree(&ir, &ll), "{m:?} {s:?}");
                    }
                } else {
                    // out of fuel: nothing the IR does not print with it
                    let prefix = ir.events.starts_with(&ll.events);
                    assert!(prefix, "{m:?} {s:?} {:?}", ll.events);
                }
                if want == IrEnd::Timeout {
                    assert_eq!(got, GraphEnd::Timeout, "{m:?} {s:?}");
                    // with enough fuel the graph gets past what the IR
                    // printed before it ran out: more fuel until it does
                    let mut more = 16;
                    loop {
                        let mut far = init.clone();
                        let end = run_graph(&[], &g.blocks, &mut far, more, m);
                        if far.events.starts_with(&ir.events) {
                            break;
                        }
                        let short = end == GraphEnd::Timeout && more < 1 << 16;
                        assert!(short, "{m:?} {s:?} {:?}", ir.events);
                        more *= 4;
                    }
                    if !ir.events.is_empty() {
                        printing_timeouts += 1;
                    }
                }
            }
            // when the IR ends, the graph ends the same way with enough fuel
            let (mut ir, mut ll) = (init.clone(), init.clone());
            let want = run_ir(&s, &mut ir, 40, &[], m);
            if want != IrEnd::Timeout {
                finished += 1;
                faults += matches!(want, IrEnd::Fault(_)) as u32;
                let got = run_graph(&[], &g.blocks, &mut ll, 1 << 20, m);
                assert!(same_end(&want, &got), "{m:?} {s:?} {want:?} {got:?}");
                assert_eq!(ir.events, ll.events, "{m:?} {s:?}");
                if got == GraphEnd::Ret {
                    assert!(agree(&ir, &ll), "{m:?} {s:?}");
                }
            } else {
                timeouts += 1;
            }
        }
    }
    let counts = format!(
        "{finished} ended, {faults} faults, {timeouts} not, \
         {printing_timeouts} out of fuel after some events"
    );
    assert!(
        finished > 4000
            && faults > 500
            && timeouts > 200
            && printing_timeouts > 100,
        "{counts}"
    );
}

// ----- calls of Tiger functions ----------------------------------------------

/// The graphs of the functions `fs` and of `main`.
fn compile_prog(
    fs: &[Fun],
    main: &Stm,
    m: Mode,
) -> (Vec<LFun>, Vec<BasicBlock>) {
    let lfs = compile_funs(fs, m).expect("the functions compile");
    let g = compile_body(main, m).expect("main compiles");
    (lfs, g.blocks)
}

/// `fact(n) = if 0 < n then n * fact(n - 1) else 1`, `even` and `odd` of
/// each other, `rep(n, s)`, `n` copies of `s`, and two with an empty body,
/// whose result needs registers past those of the body:
/// `next(n) = (n + 1) * n`, and `unset(n) = (t1 + 1) * t1` of a temporary
/// that is never set, so `0`.  The callee's `t1` is not the caller's.
fn calls() -> Vec<Fun> {
    use BinOp::*;
    let (t, c) = (Exp::Temp, Exp::Const);
    let call = |d: Dst, k: u32, xs: Vec<Arg>| Stm::Call(Some(d), k, args(xs));
    let fact = Fun {
        params: vec![Dst::Int(0)],
        body: Stm::If(
            bin(Lt, c(0), t(0)),
            Box::new(seq(
                call(Dst::Int(1), 0, vec![Arg::Int(bin(Sub, t(0), c(1)))]),
                Stm::Move(1, bin(Mul, t(0), t(1))),
            )),
            Box::new(Stm::Move(1, c(1))),
        ),
        result: Arg::Int(t(1)),
    };
    let parity = |other: u32, at_zero: i64| Fun {
        params: vec![Dst::Int(0)],
        body: Stm::If(
            bin(Eq, t(0), c(0)),
            Box::new(Stm::Move(1, c(at_zero))),
            Box::new(call(
                Dst::Int(1),
                other,
                vec![Arg::Int(bin(Sub, t(0), c(1)))],
            )),
        ),
        result: Arg::Int(t(1)),
    };
    let rep = Fun {
        params: vec![Dst::Int(0), Dst::Ptr(0)],
        body: Stm::If(
            bin(Lt, c(0), t(0)),
            Box::new(seq(
                call(
                    Dst::Ptr(1),
                    3,
                    vec![
                        Arg::Int(bin(Sub, t(0), c(1))),
                        Arg::Ptr(PExp::Temp(0)),
                    ],
                ),
                Stm::RtCall(
                    Some(Dst::Ptr(1)),
                    Rt::Lib(Lib::Concat),
                    args(vec![
                        Arg::Ptr(PExp::Temp(0)),
                        Arg::Ptr(PExp::Temp(1)),
                    ]),
                ),
            )),
            Box::new(Stm::PMove(1, PExp::Str(2))),
        ),
        result: Arg::Ptr(PExp::Temp(1)),
    };
    let next = Fun {
        params: vec![Dst::Int(0)],
        body: Stm::Nop,
        result: Arg::Int(bin(Mul, bin(Add, t(0), c(1)), t(0))),
    };
    let unset = Fun {
        params: vec![Dst::Int(0)],
        body: Stm::Nop,
        result: Arg::Int(bin(Mul, bin(Add, t(1), c(1)), t(1))),
    };
    vec![fact, parity(2, 1), parity(1, 0), rep, next, unset]
}

#[test]
fn calls_return_to_the_caller() {
    let (t, c) = (Exp::Temp, Exp::Const);
    let call = |d: Dst, k: u32, xs: Vec<Arg>| Stm::Call(Some(d), k, args(xs));
    let fs = calls();
    // t1 := 7; t0 := fact(5); t2 := even(7); t3 := odd(t1);
    // p0 := rep(3, "ab"); print(p0); t4 := next(5); t5 := unset(5)
    let main = [
        Stm::Move(1, c(7)),
        call(Dst::Int(0), 0, vec![Arg::Int(c(5))]),
        call(Dst::Int(2), 1, vec![Arg::Int(c(7))]),
        call(Dst::Int(3), 2, vec![Arg::Int(t(1))]),
        call(Dst::Ptr(0), 3, vec![Arg::Int(c(3)), Arg::Ptr(PExp::Str(0))]),
        Stm::RtCall(
            None,
            Rt::Sys(Sys::Print),
            args(vec![Arg::Ptr(PExp::Temp(0))]),
        ),
        call(Dst::Int(4), 4, vec![Arg::Int(c(5))]),
        call(Dst::Int(5), 5, vec![Arg::Int(c(5))]),
    ]
    .into_iter()
    .rev()
    .reduce(|b, a| seq(a, b))
    .unwrap();
    for m in MODES {
        let (lfs, bs) = compile_prog(&fs, &main, m);
        let mut init = State::default();
        put_literals(&mut init, m);
        let (mut ir, mut ll) = (init.clone(), init.clone());
        assert_eq!(run_ir(&main, &mut ir, 100, &fs, m), IrEnd::Done);
        assert_eq!(run_graph(&lfs, &bs, &mut ll, 1000, m), GraphEnd::Ret);
        for st in [&ir, &ll] {
            let got: Vec<i128> = (0..6).map(|t| read(st, t, m)).collect();
            assert_eq!(got, vec![120, 7, 0, 1, 30, 0], "{m:?}");
            assert_eq!(st.events, vec![Event::Out(b"ababab".to_vec())]);
        }
        assert_eq!(read_ptr(&ir, 0), read_ptr(&ll, 0), "{m:?}");
    }
}

#[test]
fn the_end_of_a_callee_is_the_end_of_the_caller() {
    use BinOp::*;
    let (t, c) = (Exp::Temp, Exp::Const);
    let print = |p: PExp| {
        Stm::RtCall(None, Rt::Sys(Sys::Print), args(vec![Arg::Ptr(p)]))
    };
    let fun = |body: Stm, result: Arg| Fun {
        params: vec![Dst::Int(0)],
        body,
        result,
    };
    let div0 = || bin(Div, t(0), c(0));
    let exit = |x: i64| {
        Stm::RtCall(None, Rt::Sys(Sys::Exit), args(vec![Arg::Int(c(x))]))
    };
    let recur = Stm::Call(None, 0, args(vec![Arg::Int(t(0))]));
    let cases = [
        // a fault in the body, or in the result
        (
            fun(Stm::Move(1, div0()), Arg::Int(t(1))),
            IrEnd::Fault(Fault::DivByZero),
        ),
        (
            fun(print(PExp::Str(0)), Arg::Int(div0())),
            IrEnd::Fault(Fault::DivByZero),
        ),
        // `exit`
        (fun(exit(3), Arg::Int(t(0))), IrEnd::Exit(3)),
        // no end: print, then call itself
        (
            fun(seq(print(PExp::Str(0)), recur), Arg::Int(t(0))),
            IrEnd::Timeout,
        ),
    ];
    let main = seq(
        Stm::Call(Some(Dst::Int(0)), 0, args(vec![Arg::Int(c(1))])),
        print(PExp::Str(1)),
    );
    let cases: Vec<(Vec<Fun>, IrEnd)> =
        cases.into_iter().map(|(f, e)| (vec![f], e)).collect();
    for m in MODES {
        let mut init = State::default();
        put_literals(&mut init, m);
        for (fs, want) in &cases {
            let (lfs, bs) = compile_prog(fs, &main, m);
            for fuel in [0, 1, 2, 5, 9] {
                let (mut ir, mut ll) = (init.clone(), init.clone());
                let got_ir = run_ir(&main, &mut ir, fuel, fs, m);
                let got = run_graph(&lfs, &bs, &mut ll, fuel, m);
                if fuel == 0 {
                    // out of fuel at the first call, on both sides
                    assert_eq!(got_ir, IrEnd::Timeout);
                    assert_eq!(got, GraphEnd::Timeout);
                }
                assert!(fuel == 0 || got_ir == *want, "{m:?} {got_ir:?}");
                if got == GraphEnd::Timeout {
                    // a prefix of the IR's events
                    assert!(ir.events.starts_with(&ll.events), "{m:?}");
                } else {
                    assert!(same_end(&got_ir, &got), "{m:?} {got:?}");
                    assert_eq!(ir.events, ll.events, "{m:?}");
                }
                if *want == IrEnd::Timeout {
                    // the IR prints once a call; the graph gets past that
                    // with more fuel
                    assert_eq!(got, GraphEnd::Timeout, "{m:?}");
                    let mut far = init.clone();
                    let end = run_graph(&lfs, &bs, &mut far, 3 * fuel + 3, m);
                    assert_eq!(end, GraphEnd::Timeout, "{m:?}");
                    assert!(far.events.starts_with(&ir.events), "{m:?}");
                }
            }
            // with enough fuel, the graph ends as the IR does
            if *want != IrEnd::Timeout {
                let (mut ir, mut ll) = (init.clone(), init.clone());
                assert_eq!(run_ir(&main, &mut ir, 9, fs, m), *want);
                let got = run_graph(&lfs, &bs, &mut ll, 100, m);
                assert!(same_end(want, &got), "{m:?} {got:?}");
                assert_eq!(ir.events, ll.events, "{m:?}");
            }
        }
        // a callee that has no room for its string: the program ends,
        // after the output before it, while the IR goes on
        let concat = Stm::RtCall(
            Some(Dst::Ptr(1)),
            Rt::Lib(Lib::Concat),
            args(vec![Arg::Ptr(PExp::Str(0)), Arg::Ptr(PExp::Str(1))]),
        );
        let fs = vec![fun(seq(print(PExp::Str(0)), concat), Arg::Int(t(0)))];
        let (lfs, bs) = compile_prog(&fs, &main, m);
        let (mut ir, mut ll) = (init.clone(), init.clone());
        ll.room = word_size(m) as u64 + 4;
        assert_eq!(run_graph(&lfs, &bs, &mut ll, 9, m), GraphEnd::OutOfMemory);
        assert_eq!(ll.events, vec![Event::Out(b"ab".to_vec())], "{m:?}");
        assert_eq!(run_ir(&main, &mut ir, 9, &fs, m), IrEnd::Done);
        assert!(ir.events.starts_with(&ll.events));
    }
}

#[test]
fn random_functions_match_the_ir() {
    let mut r = Rng(0xf00_ca11_5eed_0001);
    let (mut finished, mut faults, mut timeouts) = (0, 0, 0);
    let mut printing_timeouts = 0;
    for _ in 0..1500 {
        let m = MODES[r.below(4) as usize];
        let (p, cert) = gen_fprog(&mut r);
        assert!(check_shapes(&p, &cert), "{p:?}");
        let (fs, s) = (&p.funs, &p.main);
        let lfs = compile_funs(fs, m).expect("the functions compile");
        let g = compile_body(s, m).expect("main compiles");
        for _ in 0..3 {
            let mut init = gen_init(&mut r, m);
            // calls one to three deep
            init.regs.insert(0, 1 + r.below(3) as i64);
            let agree = |a: &State, b: &State| {
                (0..g.base).all(|t| {
                    read(a, t, m) == read(b, t, m)
                        && read_ptr(a, t) == read_ptr(b, t)
                })
            };
            for fuel in [0, 1, 3, 10] {
                let (mut ir, mut ll) = (init.clone(), init.clone());
                let want = run_ir(s, &mut ir, fuel, fs, m);
                let got = run_graph(&lfs, &g.blocks, &mut ll, fuel, m);
                // as in `random_graphs_match_the_ir`
                assert!(!matches!(got, GraphEnd::Undefined(_)), "{m:?} {p:?}");
                if got != GraphEnd::Timeout {
                    let ok = same_end(&want, &got);
                    assert!(ok, "{m:?} {p:?} {want:?} {got:?}");
                    assert_eq!(ir.events, ll.events, "{m:?} {p:?}");
                    if got == GraphEnd::Ret {
                        assert!(agree(&ir, &ll), "{m:?} {p:?}");
                    }
                } else {
                    let prefix = ir.events.starts_with(&ll.events);
                    assert!(prefix, "{m:?} {p:?} {:?}", ll.events);
                }
                if want == IrEnd::Timeout {
                    assert_eq!(got, GraphEnd::Timeout, "{m:?} {p:?}");
                    let mut more = 16;
                    loop {
                        let mut far = init.clone();
                        let end = run_graph(&lfs, &g.blocks, &mut far, more, m);
                        if far.events.starts_with(&ir.events) {
                            break;
                        }
                        let short = end == GraphEnd::Timeout && more < 1 << 16;
                        assert!(short, "{m:?} {p:?} {:?}", ir.events);
                        more *= 4;
                    }
                    if !ir.events.is_empty() {
                        printing_timeouts += 1;
                    }
                }
            }
            let (mut ir, mut ll) = (init.clone(), init.clone());
            let want = run_ir(s, &mut ir, 12, fs, m);
            if want != IrEnd::Timeout {
                finished += 1;
                faults += matches!(want, IrEnd::Fault(_)) as u32;
                let got = run_graph(&lfs, &g.blocks, &mut ll, 1 << 20, m);
                assert!(same_end(&want, &got), "{m:?} {p:?} {want:?} {got:?}");
                assert_eq!(ir.events, ll.events, "{m:?} {p:?}");
                if got == GraphEnd::Ret {
                    assert!(agree(&ir, &ll), "{m:?} {p:?}");
                }
            } else {
                timeouts += 1;
            }
        }
    }
    let (returns, nested) = returns();
    let counts = format!(
        "{finished} ended, {faults} faults, {timeouts} not, \
         {printing_timeouts} out of fuel after some events; \
         {returns} returns, {nested} of them to a callee"
    );
    assert!(
        finished > 3000
            && faults > 600
            && timeouts > 600
            && printing_timeouts > 100
            && returns > 5000
            && nested > 1000,
        "{counts}"
    );
}

// ----- whole programs --------------------------------------------------------

/// The blocks of a compiled program, in all.
fn nblocks(lp: &LProg) -> usize {
    lp.main.blocks.len() + lp.funs.iter().map(|f| f.blocks.len()).sum::<usize>()
}

/// Lists of passes for `compile`: none, each alone, and all of them.
fn pass_lists() -> Vec<Vec<Pass>> {
    let all = vec![
        Pass::Simplify,
        Pass::FoldBranches,
        Pass::Unroll { max_body: 100 },
    ];
    let mut lists = vec![vec![]];
    lists.extend(all.iter().map(|p| vec![*p]));
    lists.push(all);
    lists
}

/// The program of `calls_return_to_the_caller`, through the whole
/// compiler with each list of passes, from the start state.
#[test]
fn a_program_compiles_through_the_pipeline() {
    let c = Exp::Const;
    let call = |d: Dst, k: u32, xs: Vec<Arg>| Stm::Call(Some(d), k, args(xs));
    // t0 := fact(5); t2 := odd(7); p0 := rep(3, "ab"); print(p0)
    let main = || {
        [
            call(Dst::Int(0), 0, vec![Arg::Int(c(5))]),
            call(Dst::Int(2), 2, vec![Arg::Int(c(7))]),
            call(Dst::Ptr(0), 3, vec![Arg::Int(c(3)), Arg::Ptr(PExp::Str(0))]),
            Stm::RtCall(
                None,
                Rt::Sys(Sys::Print),
                args(vec![Arg::Ptr(PExp::Temp(0))]),
            ),
        ]
        .into_iter()
        .rev()
        .reduce(|b, a| seq(a, b))
        .unwrap()
    };
    let strs = || LITS.iter().map(|s| s.to_vec()).collect();
    for m in MODES {
        for passes in pass_lists() {
            let p = Prog {
                strs: strs(),
                funs: calls(),
                main: main(),
            };
            let lp = compile(&passes, p, m).expect("compiles");
            let mut st = start(&lp.strs, &[], m);
            let end = run_lprog(&lp, &mut st, 1000, m);
            assert_eq!(end, GraphEnd::Ret, "{m:?} {passes:?}");
            assert_eq!((read(&st, 0, m), read(&st, 2, m)), (120, 1));
            assert_eq!(st.events, vec![Event::Out(b"ababab".to_vec())]);
        }
    }
}

/// The source's run with the least fuel `f` (a power of two, up to 128)
/// for which `ok` holds of it, if any.
fn source_with(
    p: &Prog,
    init: &State,
    m: Mode,
    ok: impl Fn(&IrEnd, &State) -> bool,
) -> Option<(IrEnd, State)> {
    (0..8).map(|i| 1u64 << i).find_map(|f| {
        let mut st = init.clone();
        let end = run_ir(&p.main, &mut st, f, &p.funs, m);
        ok(&end, &st).then_some((end, st))
    })
}

/// Each claim of `theorem_compile_correct` on random programs, compiled
/// with random passes, against the unoptimised source: what the machine
/// does with some fuel, the source does with some fuel, and the other way
/// round.
#[test]
fn random_programs_match_the_source() {
    let mut r = Rng(0x50_0ace_5eed_0001);
    let (mut ended, mut timeouts, mut changed) = (0, 0, 0);
    for _ in 0..600 {
        let m = MODES[r.below(4) as usize];
        // the source, and copies of it for the compiler
        let seed = r.0;
        let (p, cert) = gen_source(&mut r);
        let (copy, _) = gen_source(&mut Rng(seed));
        let (plain, _) = gen_source(&mut Rng(seed));
        assert!(check_shapes(&p, &cert), "{p:?}");
        let passes = gen_passes(&mut r);
        let lp = compile(&passes, copy, m).expect("compiles");
        let lp0 = compile(&[], plain, m).expect("compiles");
        changed += (nblocks(&lp) != nblocks(&lp0)) as u32;
        let base = lp.main.base;
        let agree = |a: &State, b: &State| {
            (0..base).all(|t| {
                read(a, t, m) == read(b, t, m)
                    && read_ptr(a, t) == read_ptr(b, t)
            })
        };
        for _ in 0..2 {
            let input: Vec<u8> =
                (0..r.below(4)).map(|_| r.below(256) as u8).collect();
            // the source with its literals, the machine with the compiled
            // program's
            let init = start(&p.strs, &input, m);
            let linit = start(&lp.strs, &input, m);
            // what the machine does with some fuel, the source does with
            // some fuel
            for fuel in [0, 1, 3, 10, 40] {
                let mut ll = linit.clone();
                let got = run_lprog(&lp, &mut ll, fuel, m);
                assert!(!matches!(got, GraphEnd::Undefined(_)), "{m:?} {p:?}");
                let found = if got == GraphEnd::Timeout {
                    source_with(&p, &init, m, |_, ir| {
                        ir.events.starts_with(&ll.events)
                    })
                } else {
                    source_with(&p, &init, m, |end, _| *end != IrEnd::Timeout)
                };
                let (want, ir) = found.expect("the source gets as far");
                if got != GraphEnd::Timeout {
                    let ok = same_end(&want, &got);
                    assert!(ok, "{m:?} {passes:?} {p:?} {want:?} {got:?}");
                    assert_eq!(ir.events, ll.events, "{m:?} {p:?}");
                    if got == GraphEnd::Ret {
                        assert!(agree(&ir, &ll), "{m:?} {passes:?} {p:?}");
                    }
                }
            }
            // what the source does, the machine does with some fuel
            let mut ir = init.clone();
            let want = run_ir(&p.main, &mut ir, 12, &p.funs, m);
            let mut ll = linit.clone();
            if want != IrEnd::Timeout {
                ended += 1;
                let got = run_lprog(&lp, &mut ll, 1 << 20, m);
                assert!(same_end(&want, &got), "{m:?} {p:?} {want:?} {got:?}");
                assert_eq!(ir.events, ll.events, "{m:?} {p:?}");
                if got == GraphEnd::Ret {
                    assert!(agree(&ir, &ll), "{m:?} {passes:?} {p:?}");
                }
            } else {
                // out of fuel: with enough fuel the machine gets past the
                // source's events
                timeouts += 1;
                let mut more = 16;
                loop {
                    let mut far = linit.clone();
                    let end = run_lprog(&lp, &mut far, more, m);
                    if far.events.starts_with(&ir.events) {
                        break;
                    }
                    let short = end == GraphEnd::Timeout && more < 1 << 16;
                    assert!(short, "{m:?} {p:?} {:?}", ir.events);
                    more *= 4;
                }
            }
        }
    }
    let counts = format!(
        "{ended} ended, {timeouts} not; the passes changed {changed} of 600"
    );
    assert!(ended > 800 && timeouts > 150 && changed > 150, "{counts}");
}
