// SPDX-License-Identifier: LicenseRef-MITNC-1.0

//! Tests of binary operators: the opcodes, precedence, associativity,
//! bad operands, and positions.

mod common;
use common::{and, int, op, or, parse};
use tiger_ast::ast::Opcode;

const OPERATORS: &[(&str, Opcode)] = &[
    ("*", Opcode::Mul),
    ("/", Opcode::Div),
    ("+", Opcode::Add),
    ("-", Opcode::Sub),
    ("=", Opcode::Eq),
    ("<>", Opcode::Neq),
    (">", Opcode::Gt),
    ("<", Opcode::Lt),
    (">=", Opcode::Ge),
    ("<=", Opcode::Le),
];

#[test]
fn every_binary_operator_maps_to_its_opcode() {
    for &(text, code) in OPERATORS {
        let input = format!("12 {text} 34");
        assert_eq!(parse(&input), Ok(op(int(12), code, int(34), 3)), "{input}");
    }
}

#[test]
fn each_recursive_tier_associates_to_the_left() {
    for &(text, code) in OPERATORS.iter().filter(|(_, code)| {
        matches!(code, Opcode::Mul | Opcode::Div | Opcode::Add | Opcode::Sub)
    }) {
        let input = format!("8 {text} 4 {text} 2");
        assert_eq!(
            parse(&input),
            Ok(op(op(int(8), code, int(4), 2), code, int(2), 6)),
            "{input}"
        );
    }
    assert_eq!(
        parse("8 - 4 + 2"),
        Ok(op(
            op(int(8), Opcode::Sub, int(4), 2),
            Opcode::Add,
            int(2),
            6
        ))
    );
    assert_eq!(
        parse("8 / 4 * 2"),
        Ok(op(
            op(int(8), Opcode::Div, int(4), 2),
            Opcode::Mul,
            int(2),
            6
        ))
    );
}

#[test]
fn adjacent_precedence_tiers_bind_in_both_operand_positions() {
    for (lo, low, hi, high) in [
        ("+", Opcode::Add, "*", Opcode::Mul),
        ("<", Opcode::Lt, "+", Opcode::Add),
    ] {
        let input = format!("1 {lo} 2 {hi} 3");
        assert_eq!(
            parse(&input),
            Ok(op(int(1), low, op(int(2), high, int(3), 6), 2)),
            "{input}"
        );
        let input = format!("1 {hi} 2 {lo} 3");
        assert_eq!(
            parse(&input),
            Ok(op(op(int(1), high, int(2), 2), low, int(3), 6)),
            "{input}"
        );
    }
}

#[test]
fn and_or_are_rewritten_into_if() {
    assert_eq!(parse("1 & 2"), Ok(and(int(1), int(2), 2)));
    assert_eq!(parse("1 | 2"), Ok(or(int(1), int(2), 2)));
}

#[test]
fn and_or_associate_to_the_left() {
    assert_eq!(
        parse("8 & 4 & 2"),
        Ok(and(and(int(8), int(4), 2), int(2), 6))
    );
    assert_eq!(parse("8 | 4 | 2"), Ok(or(or(int(8), int(4), 2), int(2), 6)));
}

#[test]
fn and_binds_below_comparison_and_or_below_and() {
    let lt = |a, b, pos| op(a, Opcode::Lt, b, pos);
    assert_eq!(
        parse("1 & 2 < 3"),
        Ok(and(int(1), lt(int(2), int(3), 6), 2))
    );
    assert_eq!(
        parse("1 < 2 & 3"),
        Ok(and(lt(int(1), int(2), 2), int(3), 6))
    );
    assert_eq!(
        parse("1 | 2 & 3"),
        Ok(or(int(1), and(int(2), int(3), 6), 2))
    );
    assert_eq!(
        parse("1 & 2 | 3"),
        Ok(or(and(int(1), int(2), 2), int(3), 6))
    );
}

#[test]
fn parentheses_override_precedence() {
    assert_eq!(
        parse("(1 + 2) * 3"),
        Ok(op(
            op(int(1), Opcode::Add, int(2), 3),
            Opcode::Mul,
            int(3),
            8
        ))
    );
    assert_eq!(
        parse("1 < (2 < 3)"),
        Ok(op(int(1), Opcode::Lt, op(int(2), Opcode::Lt, int(3), 7), 2))
    );
}

#[test]
fn comparisons_cannot_be_chained_without_parentheses() {
    for first in ["=", "<>", ">", "<", ">=", "<="] {
        for second in ["=", "<>", ">", "<", ">=", "<="] {
            let input = format!("1 {first} 2 {second} 3");
            assert!(parse(&input).is_err(), "{input}");
        }
    }
}

#[test]
fn binary_operators_require_both_operands() {
    let texts = OPERATORS.iter().map(|&(text, _)| text);
    for text in texts.chain(["&", "|"]) {
        let input = format!("1 {text}");
        assert!(parse(&input).is_err(), "{input}");
        // A leading minus is a valid unary expression.
        if text != "-" {
            let input = format!("{text} 1");
            assert!(parse(&input).is_err(), "{input}");
        }
    }
}
