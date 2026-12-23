// SPDX-License-Identifier: LicenseRef-MITNC-1.0

//! Lower a program, check its IR with the checkers of `tiger-opt`, and run
//! it on the interpreter.

#![allow(dead_code)] // each test crate uses part of this

use tiger_ast::ast::Expr;
use tiger_ast::{lexer::Lexer, tiger::ExpParser};
use tiger_opt::sem::{Mode, Overflow, Width};
use tiger_opt::shape::check_shapes;
use tiger_opt::wf::check_prog;
use tiger_semant::{Lowered, lower};
use tiger_testkit::ir;

/// 64-bit words, wrapping arithmetic.
pub const MODE: Mode = Mode {
    width: Width::W64,
    overflow: Overflow::Wrap,
};

/// Enough fuel for every program here, and little enough that a program
/// which loops forever (a wrong `break`, say) times out quickly.
pub const FUEL: u64 = 1 << 20;

pub fn parse(source: &str) -> Expr {
    ExpParser::new()
        .parse(Lexer::new(source))
        .unwrap_or_else(|error| panic!("{source}\n{error}"))
}

/// Lower `source`, which must check, and check its IR.
pub fn lowered(source: &str) -> Lowered {
    let mut program = parse(source);
    let (report, lowered) = lower(&mut program);
    if let Err(error) = &report.result {
        panic!("{source}\n{}", error.render(source));
    }
    let lowered = lowered.expect("a checked program is lowered");
    assert!(
        check_prog(&lowered.prog),
        "not well-formed:\n{source}\n{:#?}",
        lowered.prog
    );
    assert!(
        check_shapes(&lowered.prog, &lowered.cert),
        "not well-typed:\n{source}\n{:#?}\n{:#?}",
        lowered.prog,
        lowered.cert
    );
    lowered
}

/// Lower `source` and run it on `input`.
pub fn run(source: &str, input: &[u8]) -> ir::Run {
    ir::run(&lowered(source).prog, input, MODE, FUEL)
}
