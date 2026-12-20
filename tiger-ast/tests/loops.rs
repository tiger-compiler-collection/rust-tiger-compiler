// SPDX-License-Identifier: LicenseRef-MITNC-1.0

//! Tests of `while` and `for`: the parts, the end of a body, and a
//! dangling `else` after a body.

mod common;
use common::{assign, call, if_expr, int, name, op, parse, read, seq};
use tiger_ast::ast::{Expr, Opcode, Pos};

fn while_loop(test: Expr, body: Expr, pos: Pos) -> Expr {
    Expr::While {
        test: Box::new(test),
        body: Box::new(body),
        pos,
    }
}

fn for_loop(
    iter_id: &str,
    iter_init: Expr,
    iter_end: Expr,
    body: Expr,
    pos: Pos,
) -> Expr {
    Expr::For {
        iter_id: iter_id.into(),
        escape: true,
        iter_init: Box::new(iter_init),
        iter_end: Box::new(iter_end),
        body: Box::new(body),
        pos,
    }
}

#[test]
fn while_loop_has_a_test_and_a_body() {
    assert_eq!(
        parse("while x do y"),
        Ok(while_loop(read(name("x", 6)), read(name("y", 11)), 0))
    );
}

#[test]
fn for_loop_has_an_index_bounds_and_a_body() {
    assert_eq!(
        parse("for i := 0 to 10 do f(i)"),
        Ok(for_loop(
            "i",
            int(0),
            int(10),
            call("f", vec![read(name("i", 22))], 20),
            0
        ))
    );
}

#[test]
fn for_index_starts_out_escaping() {
    // Only escape analysis can tell whether a nested function uses the index,
    // so until it runs the index is taken to escape.
    assert!(matches!(
        parse("for i := 0 to 1 do ()"),
        Ok(Expr::For { escape: true, .. })
    ));
}

#[test]
fn loop_tests_and_bounds_accept_binary_expressions() {
    assert_eq!(
        parse("while i < 10 do i := i + 1"),
        Ok(while_loop(
            op(read(name("i", 6)), Opcode::Lt, int(10), 8),
            assign(
                name("i", 16),
                op(read(name("i", 21)), Opcode::Add, int(1), 23),
                18
            ),
            0
        ))
    );
    assert_eq!(
        parse("for i := a + 1 to f(n) * 2 do ()"),
        Ok(for_loop(
            "i",
            op(read(name("a", 9)), Opcode::Add, int(1), 11),
            op(
                call("f", vec![read(name("n", 20))], 18),
                Opcode::Mul,
                int(2),
                23
            ),
            seq(vec![]),
            0
        ))
    );
}

#[test]
fn loop_body_extends_as_far_as_possible() {
    // A body ends with an expression, so a trailing operator belongs to the
    // body rather than making the whole loop an operand.
    assert_eq!(
        parse("while a do b + 1"),
        Ok(while_loop(
            read(name("a", 6)),
            op(read(name("b", 11)), Opcode::Add, int(1), 13),
            0
        ))
    );
    assert_eq!(
        parse("while a do x := x + 1"),
        Ok(while_loop(
            read(name("a", 6)),
            assign(
                name("x", 11),
                op(read(name("x", 16)), Opcode::Add, int(1), 18),
                13
            ),
            0
        ))
    );
}

#[test]
fn nested_for_loops_keep_their_own_indices() {
    assert_eq!(
        parse("for i := 0 to n do for j := i to n do f(i, j)"),
        Ok(for_loop(
            "i",
            int(0),
            read(name("n", 14)),
            for_loop(
                "j",
                read(name("i", 28)),
                read(name("n", 33)),
                call("f", vec![read(name("i", 40)), read(name("j", 43))], 38),
                19
            ),
            0
        ))
    );
}

#[test]
fn break_is_an_ordinary_expression_in_or_out_of_a_loop() {
    // Whether a `break` sits inside a loop is checked by semantic analysis,
    // not by the grammar.
    assert_eq!(
        parse("while 1 do break"),
        Ok(while_loop(int(1), Expr::Break(11), 0))
    );
    assert_eq!(
        parse("for i := 0 to 1 do break"),
        Ok(for_loop("i", int(0), int(1), Expr::Break(19), 0))
    );
    assert_eq!(
        parse("if a then break"),
        Ok(if_expr(read(name("a", 3)), Expr::Break(10), None, 0))
    );
}

#[test]
fn loop_body_can_be_a_sequence_ending_in_break() {
    assert_eq!(
        parse("while 1 do (f(); break)"),
        Ok(while_loop(
            int(1),
            seq(vec![(call("f", vec![], 12), 12), (Expr::Break(17), 17)]),
            0
        ))
    );
}

#[test]
fn else_after_a_closed_loop_body_belongs_to_the_outer_if() {
    assert_eq!(
        parse("if a then while b do c else d"),
        Ok(if_expr(
            read(name("a", 3)),
            while_loop(read(name("b", 16)), read(name("c", 21)), 10),
            Some(read(name("d", 28))),
            0
        ))
    );
    assert_eq!(
        parse("if a then for i := 0 to 1 do b else c"),
        Ok(if_expr(
            read(name("a", 3)),
            for_loop("i", int(0), int(1), read(name("b", 29)), 10),
            Some(read(name("c", 36))),
            0
        ))
    );
}

#[test]
fn else_inside_a_loop_body_belongs_to_the_nearest_if() {
    assert_eq!(
        parse("if a then while b do if c then d else e"),
        Ok(if_expr(
            read(name("a", 3)),
            while_loop(
                read(name("b", 16)),
                if_expr(
                    read(name("c", 24)),
                    read(name("d", 31)),
                    Some(read(name("e", 38))),
                    21
                ),
                10
            ),
            None,
            0
        ))
    );
}

#[test]
fn loop_body_can_be_an_if_without_else() {
    assert_eq!(
        parse("for i := 0 to 1 do if a then b"),
        Ok(for_loop(
            "i",
            int(0),
            int(1),
            if_expr(read(name("a", 22)), read(name("b", 29)), None, 19),
            0
        ))
    );
}

#[test]
fn loops_can_be_sequence_elements_and_call_arguments() {
    assert_eq!(
        parse("(while a do b; c)"),
        Ok(seq(vec![
            (while_loop(read(name("a", 7)), read(name("b", 12)), 1), 1),
            (read(name("c", 15)), 15),
        ]))
    );
    assert_eq!(
        parse("f(for i := 0 to 1 do ())"),
        Ok(call(
            "f",
            vec![for_loop("i", int(0), int(1), seq(vec![]), 2)],
            0
        ))
    );
}

#[test]
fn loop_can_be_an_assignment_value() {
    // A loop produces no value; rejecting this is left to type checking.
    assert_eq!(
        parse("x := while a do b"),
        Ok(assign(
            name("x", 0),
            while_loop(read(name("a", 11)), read(name("b", 16)), 5),
            2
        ))
    );
}

#[test]
fn comments_between_loop_tokens_preserve_source_positions() {
    assert_eq!(
        parse("while/*c*/x/*c*/do/*c*/y "),
        Ok(while_loop(read(name("x", 10)), read(name("y", 23)), 0))
    );
}

#[test]
fn malformed_loops_are_rejected() {
    for input in [
        "while",
        "while a",
        "while a do",
        "while do b",
        "while a b",
        "do b",
        "while a do b do c",
        "while a do b end",
        "for",
        "for i",
        "for i :=",
        "for i := 0",
        "for i := 0 to",
        "for i := 0 to 1",
        "for i := 0 to 1 do",
        "for i = 0 to 1 do x",
        "for := 0 to 1 do x",
        "for i to 1 do x",
        "for i := 0 do x",
        "for i := 0 to 1 x",
        "for 1 := 0 to 1 do x",
        "for a.b := 0 to 1 do x",
        "for a[0] := 0 to 1 do x",
    ] {
        assert!(parse(input).is_err(), "{input:?}");
    }
}
