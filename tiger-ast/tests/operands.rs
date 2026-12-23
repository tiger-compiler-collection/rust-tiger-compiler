// SPDX-License-Identifier: LicenseRef-MITNC-1.0

//! Tests of the expressions that the SML grammar of Tiger accepts as
//! operands.

mod common;
use common::{and, assign, call, if_expr, int, name, neg, op, or, parse, read};
use tiger_ast::ast::{Expr, Opcode, Pos};

fn let_expr(body: Expr, pos: Pos) -> Expr {
    Expr::Let {
        decs: vec![],
        body: Box::new(body),
        pos,
    }
}

#[test]
fn if_expression_can_be_an_unparenthesized_operand() {
    assert_eq!(
        parse("1 + if 1 then 2 else 3"),
        Ok(op(
            int(1),
            Opcode::Add,
            if_expr(int(1), int(2), Some(int(3)), 4),
            2
        ))
    );
}

#[test]
fn let_expression_can_be_either_operand_without_parentheses() {
    assert_eq!(
        parse("1 + let in 2 end"),
        Ok(op(int(1), Opcode::Add, let_expr(int(2), 4), 2))
    );
    assert_eq!(
        parse("let in 2 end + 1"),
        Ok(op(let_expr(int(2), 0), Opcode::Add, int(1), 13))
    );
}

#[test]
fn if_operands_work_at_every_binary_precedence_level() {
    for (text, code) in [
        ("*", Opcode::Mul),
        ("/", Opcode::Div),
        ("+", Opcode::Add),
        ("-", Opcode::Sub),
        ("=", Opcode::Eq),
        ("<>", Opcode::Neq),
        ("<", Opcode::Lt),
        ("<=", Opcode::Le),
        (">", Opcode::Gt),
        (">=", Opcode::Ge),
    ] {
        // The two forms exercise both the closed and dangling-if operands.
        for has_else in [false, true] {
            let suffix = if has_else { " else 4" } else { "" };
            let input = format!("1 {text} if 2 then 3{suffix}");
            assert_eq!(
                parse(&input),
                Ok(op(
                    int(1),
                    code,
                    if_expr(
                        int(2),
                        int(3),
                        has_else.then(|| int(4)),
                        input.find("if").unwrap(),
                    ),
                    2,
                )),
                "{input}"
            );
        }
    }
}

#[test]
fn boolean_operators_keep_their_short_circuit_rewrites() {
    for has_else in [false, true] {
        let suffix = if has_else { " else 5" } else { "" };
        let input = format!("1 | 2 & if 3 then 4{suffix}");
        assert_eq!(
            parse(&input),
            Ok(or(
                int(1),
                and(
                    int(2),
                    if_expr(int(3), int(4), has_else.then(|| int(5)), 8),
                    6,
                ),
                2,
            )),
            "{input}"
        );
    }
}

#[test]
fn operators_before_an_if_keep_precedence_and_left_associativity() {
    let input = "1 + 2 * if 3 then 4 else 5 - 6";
    let conditional = if_expr(
        int(3),
        int(4),
        Some(op(int(5), Opcode::Sub, int(6), input.find('-').unwrap())),
        8,
    );
    assert_eq!(
        parse(input),
        Ok(op(
            int(1),
            Opcode::Add,
            op(int(2), Opcode::Mul, conditional, 6),
            2,
        ))
    );
    assert_eq!(
        parse("1 - 2 - if 3 then 4"),
        Ok(op(
            op(int(1), Opcode::Sub, int(2), 2),
            Opcode::Sub,
            if_expr(int(3), int(4), None, 8),
            6,
        ))
    );
    assert_eq!(
        parse("1 * 2 + if 3 then 4 else 5"),
        Ok(op(
            op(int(1), Opcode::Mul, int(2), 2),
            Opcode::Add,
            if_expr(int(3), int(4), Some(int(5)), 8),
            6,
        ))
    );
}

#[test]
fn unary_minus_accepts_control_expressions_and_keeps_their_body_extent() {
    let input = "-if 1 then 2 else 3 + 4";
    assert_eq!(
        parse(input),
        Ok(neg(
            if_expr(
                int(1),
                int(2),
                Some(op(int(3), Opcode::Add, int(4), input.find('+').unwrap())),
                1,
            ),
            0,
        ))
    );
    assert_eq!(
        parse("1 * --if 2 then 3"),
        Ok(op(
            int(1),
            Opcode::Mul,
            neg(neg(if_expr(int(2), int(3), None, 6), 5), 4),
            2,
        ))
    );
}

#[test]
fn else_binds_to_the_nearest_if_through_operator_operands() {
    for outer_else in [false, true] {
        let suffix = if outer_else { " else 6" } else { "" };
        let input = format!("if 1 then 2 + if 3 then 4 else 5{suffix}");
        assert_eq!(
            parse(&input),
            Ok(if_expr(
                int(1),
                op(
                    int(2),
                    Opcode::Add,
                    if_expr(int(3), int(4), Some(int(5)), 14),
                    12,
                ),
                outer_else.then(|| int(6)),
                0,
            )),
            "{input}"
        );
    }
}

#[test]
fn delimiters_close_control_operands_before_following_operators() {
    assert_eq!(
        parse("let in if 1 then 2 end + 3"),
        Ok(op(
            let_expr(if_expr(int(1), int(2), None, 7), 0),
            Opcode::Add,
            int(3),
            23,
        ))
    );
    assert_eq!(
        parse("1 + (if 2 then 3) * 4"),
        Ok(op(
            int(1),
            Opcode::Add,
            op(if_expr(int(2), int(3), None, 5), Opcode::Mul, int(4), 18),
            2,
        ))
    );
    assert_eq!(
        parse("f(1 + if 2 then 3 else 4, 5)"),
        Ok(call(
            "f",
            vec![
                op(
                    int(1),
                    Opcode::Add,
                    if_expr(int(2), int(3), Some(int(4)), 6),
                    4
                ),
                int(5),
            ],
            0,
        ))
    );
}

#[test]
fn loop_and_array_operands_consume_their_entire_body() {
    let input = "1 + while 2 do 3 + 4";
    assert_eq!(
        parse(input),
        Ok(op(
            int(1),
            Opcode::Add,
            Expr::While {
                test: Box::new(int(2)),
                body: Box::new(op(
                    int(3),
                    Opcode::Add,
                    int(4),
                    input.rfind('+').unwrap()
                )),
                pos: 4,
            },
            2,
        ))
    );
    let input = "1 + for i := 0 to 1 do i + 2";
    assert_eq!(
        parse(input),
        Ok(op(
            int(1),
            Opcode::Add,
            Expr::For {
                iter_id: "i".into(),
                escape: true,
                iter_init: Box::new(int(0)),
                iter_end: Box::new(int(1)),
                body: Box::new(op(
                    read(name("i", input.rfind('i').unwrap())),
                    Opcode::Add,
                    int(2),
                    input.rfind('+').unwrap(),
                )),
                pos: 4,
            },
            2,
        ))
    );
    let input = "1 + t[2] of 3 + 4";
    assert_eq!(
        parse(input),
        Ok(op(
            int(1),
            Opcode::Add,
            Expr::Array {
                type_id: "t".into(),
                size: Box::new(int(2)),
                init: Box::new(op(
                    int(3),
                    Opcode::Add,
                    int(4),
                    input.rfind('+').unwrap()
                )),
                pos: 4,
            },
            2,
        ))
    );
    assert_eq!(
        parse("-while 1 do 2"),
        Ok(neg(
            Expr::While {
                test: Box::new(int(1)),
                body: Box::new(int(2)),
                pos: 1,
            },
            0
        ))
    );
}

#[test]
fn an_assignment_operand_keeps_its_lvalue_and_right_hand_side() {
    // The target is `x`; neither `1 + x` nor `-x` is an assignment target.
    assert_eq!(
        parse("1 + x := 2 + 3"),
        Ok(op(
            int(1),
            Opcode::Add,
            assign(name("x", 4), op(int(2), Opcode::Add, int(3), 11), 6),
            2,
        ))
    );
    assert_eq!(
        parse("-x := 2"),
        Ok(neg(assign(name("x", 1), int(2), 3), 0))
    );
}

#[test]
fn comparisons_in_if_branches_do_not_form_an_outer_comparison_chain() {
    assert_eq!(
        parse("1 < if 2 then 3 else 4 < 5"),
        Ok(op(
            int(1),
            Opcode::Lt,
            if_expr(
                int(2),
                int(3),
                Some(op(int(4), Opcode::Lt, int(5), 23)),
                4
            ),
            2,
        ))
    );
    for input in [
        "1 < 2 < if 3 then 4",
        "1 < 2 < let in 3 end",
        "let in 1 end < 2 < 3",
    ] {
        assert!(parse(input).is_err(), "{input}");
    }
}

#[test]
fn malformed_control_operands_remain_syntax_errors() {
    for input in [
        "1 + if 2 then",
        "1 + if 2 then 3 else",
        "1 + let in 2",
        "1 + while 2 do",
        "1 + for i := 0 to 1 do",
        "1 + t[2] of",
        "1 + x :=",
    ] {
        assert!(parse(input).is_err(), "{input}");
    }
}
