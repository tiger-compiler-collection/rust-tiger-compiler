// SPDX-License-Identifier: LicenseRef-MITNC-1.0

//! Tests of literals and of unary minus.

mod common;
use common::{int, name, neg, op, parse, read};
use lalrpop_util::ParseError;
use tiger_ast::ast::{Expr, Opcode};
use tiger_ast::lexer::LexicalError;

#[test]
fn integer_literals_include_zero_leading_zeroes_and_i64_max() {
    for (input, value) in [
        ("0", 0),
        ("42", 42),
        ("0007", 7),
        ("9223372036854775807", i64::MAX),
    ] {
        assert_eq!(parse(input), Ok(int(value)));
    }
}

#[test]
fn overflowing_integer_reports_its_start() {
    assert_eq!(
        parse(" 9223372036854775808"),
        Err(ParseError::User {
            error: LexicalError::IntegerOverflow { at: 1 },
        })
    );
}

#[test]
fn nil_and_empty_string_are_literals() {
    assert_eq!(parse("nil"), Ok(Expr::Nil));
    assert_eq!(parse("\"\""), Ok(Expr::Str(vec![], 0)));
}

#[test]
fn literal_positions_skip_surrounding_whitespace_and_comments() {
    // An integer or `nil` has no position; a string or `break` does.
    assert_eq!(parse(" /* c */ \"x\"  "), Ok(Expr::Str(b"x".to_vec(), 9)));
    assert_eq!(parse("  break /* c */"), Ok(Expr::Break(2)));
}

#[test]
fn minus_builds_zero_minus_and_binds_more_tightly_than_multiplication() {
    assert_eq!(
        parse("-2 * 3"),
        Ok(op(neg(int(2), 0), Opcode::Mul, int(3), 3))
    );
    assert_eq!(parse("--2"), Ok(neg(neg(int(2), 1), 0)));
}

#[test]
fn unary_and_binary_minus_are_each_placed_on_their_own_sign() {
    assert_eq!(
        parse("-a * b"),
        Ok(op(
            neg(read(name("a", 1)), 0),
            Opcode::Mul,
            read(name("b", 5)),
            3
        ))
    );
    assert_eq!(
        parse("a - -b"),
        Ok(op(
            read(name("a", 0)),
            Opcode::Sub,
            neg(read(name("b", 5)), 4),
            2
        ))
    );
}

#[test]
fn malformed_literals_are_rejected() {
    for input in ["", "1 2", "1.5", "-"] {
        assert!(parse(input).is_err(), "{input:?}");
    }
}
