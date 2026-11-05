//! The modules that the emitter makes: LLVM's verifier accepts the module
//! of each random program, for both word sizes. The parts of a module that
//! the runtime depends on are as `RUNTIME_SPEC.md` gives them.

use inkwell::context::Context;
use tiger_codegen::{Error, emit};
use tiger_opt::cfg::Cfg;
use tiger_opt::compile::{LProg, compile};
use tiger_opt::ir::{
    Arg, Args, BinOp, Dst, Exp, Fun, PExp, Prog, Rt, Stm, Sys,
};
use tiger_opt::lir::{BasicBlock, Instr, LArg, LRt, Opd, POpd, Term};
use tiger_opt::sem::{Mode, Overflow, Width};
use tiger_testkit::random::*;

fn program(main: Stm) -> Prog {
    let strs = LITS.iter().map(|s| s.to_vec()).collect();
    Prog {
        strs,
        funs: vec![],
        main,
    }
}

/// The module of `lp`, as text.
fn text(lp: &LProg, w: Width) -> String {
    let cx = Context::create();
    let module = emit(&cx, lp, w, "t").unwrap_or_else(|e| panic!("{e}"));
    module.print_to_string().to_string()
}

#[test]
fn the_modules_of_random_programs_verify() {
    let mut r = Rng(0x5eed_c0de);
    for i in 0..500 {
        let m = MODES[i % 4];
        let p = match i / 4 % 5 {
            0 => gen_source(&mut r).0,
            1 => program(gen_flow(&mut r, 4, 0)),
            2 => program(gen_astm(&mut r, 4)),
            3 => program(gen_cstm(&mut r, 4)),
            _ => program(gen_mstm(&mut r, 4)),
        };
        let passes = gen_passes(&mut r);
        let lp = compile(&passes, p, m).expect("compiles");
        let cx = Context::create();
        if let Err(e) = emit(&cx, &lp, m.width, "t") {
            panic!("case {i}, {m:?}, {passes:?}: {e}");
        }
    }
}

/// `main` calls function 0 on `7` and literal 0, then compares two equal
/// literals and prints one. Function 0 divides its first parameter by
/// itself.
fn small() -> Prog {
    let f = Fun {
        params: vec![Dst::Int(0), Dst::Ptr(0)],
        body: Stm::Move(0, bin(BinOp::Div, Exp::Temp(0), Exp::Temp(0))),
        result: Arg::Int(Exp::Temp(0)),
    };
    let call = Stm::Call(
        Some(Dst::Int(0)),
        0,
        args(vec![Arg::Int(Exp::Const(7)), Arg::Ptr(PExp::Str(0))]),
    );
    let same = Exp::PtrEq(Box::new(PExp::Str(0)), Box::new(PExp::Str(1)));
    let print = Stm::RtCall(
        None,
        Rt::Sys(Sys::Print),
        Args::Cons(Arg::Ptr(PExp::Str(1)), Box::new(Args::Nil)),
    );
    Prog {
        strs: vec![b"ab".to_vec(), b"ab".to_vec()],
        funs: vec![f],
        main: seq(seq(call, Stm::Move(1, same)), print),
    }
}

#[test]
fn a_module_has_the_symbols_and_the_layout_of_the_abi() {
    let trap = |width| Mode {
        width,
        overflow: Overflow::Trap,
    };
    let lp = compile(&vec![], small(), trap(Width::W64)).unwrap();
    let t = text(&lp, Width::W64);
    // a literal: its length in a word, then its characters, aligned to a
    // word; not `unnamed_addr`, so that LLVM does not merge equal ones
    let lit = "@str.0 = private constant { i64, [2 x i8] } \
               { i64 2, [2 x i8] c\"ab\" }, align 8";
    assert!(t.contains(lit), "{t}");
    assert!(t.contains("@str.1 = private constant"), "{t}");
    assert!(!t.contains("unnamed_addr"), "{t}");
    assert!(t.contains("define internal i64 @tiger_fn_0(i64 %0, ptr %1)"));
    assert!(t.contains("define void @tiger_main()"), "{t}");
    assert!(t.contains("declare void @tiger_lib_print(ptr)"), "{t}");
    // the error handler does not return
    let fault = t.lines().find(|l| l.contains("@tiger_lib_fault(i32)"));
    let fault = fault.expect("a declaration of the error handler");
    let group = fault.rsplit(' ').next().unwrap();
    let attrs = format!("attributes {group} = {{ noreturn }}");
    assert!(t.contains(&attrs), "{t}");
    assert!(t.contains("call void @tiger_lib_fault(i32 0)"), "{t}");

    let lp = compile(&vec![], small(), trap(Width::W32)).unwrap();
    let t = text(&lp, Width::W32);
    let lit = "@str.0 = private constant { i32, [2 x i8] } \
               { i32 2, [2 x i8] c\"ab\" }, align 4";
    assert!(t.contains(lit), "{t}");
    assert!(t.contains("define internal i32 @tiger_fn_0(i32 %0, ptr %1)"));
}

/// A program of LIR whose main graph is one block.
fn one_block(instrs: Vec<Instr>, term: Term) -> LProg {
    LProg {
        strs: vec![],
        funs: vec![],
        main: Cfg {
            blocks: vec![BasicBlock { instrs, term }],
            base: 0,
        },
    }
}

#[test]
fn the_emitter_rejects_malformed_programs() {
    let malformed = |lp: LProg| {
        let cx = Context::create();
        matches!(emit(&cx, &lp, Width::W64, "t"), Err(Error::Malformed(_)))
    };
    // a block, a function or a literal that does not exist
    assert!(malformed(one_block(vec![], Term::Br(1))));
    assert!(malformed(one_block(vec![], Term::Call(None, 0, vec![], 0))));
    assert!(malformed(one_block(
        vec![Instr::PMov(0, POpd::Str(0))],
        Term::Ret
    )));
    // operands or a result of the wrong sort
    let print = LRt::Sys(Sys::Print);
    let int = vec![LArg::Int(Opd::Imm(1))];
    assert!(malformed(one_block(
        vec![Instr::Call(None, print, int)],
        Term::Ret
    )));
    let size = LRt::Lib(tiger_opt::ir::Lib::Size);
    let s = vec![LArg::Ptr(POpd::Null)];
    let to_ptr = Some(tiger_opt::lir::LDst::Ptr(0));
    assert!(malformed(one_block(
        vec![Instr::Call(to_ptr, size, s)],
        Term::Ret
    )));
}
