// SPDX-License-Identifier: LicenseRef-MITNC-1.0

//! Tests of `if-then` and `if-then-else`: the parts, the end of a
//! branch, and the `if` of a dangling `else`.

mod common;
use common::{and, assign, call, if_expr, int, name, op, parse, read, seq};
use tiger_ast::ast::Opcode;

#[test]
fn if_then_else_has_a_test_and_two_branches() {
    assert_eq!(
        parse("if a then b else c"),
        Ok(if_expr(
            read(name("a", 3)),
            read(name("b", 10)),
            Some(read(name("c", 17))),
            0
        ))
    );
}

#[test]
fn if_then_has_no_else_branch() {
    assert_eq!(
        parse("if a then b"),
        Ok(if_expr(read(name("a", 3)), read(name("b", 10)), None, 0))
    );
}

#[test]
fn tests_and_branches_accept_binary_expressions_and_assignments() {
    assert_eq!(
        parse("if a < b & c then x := 1 else x := 2"),
        Ok(if_expr(
            and(
                op(read(name("a", 3)), Opcode::Lt, read(name("b", 7)), 5),
                read(name("c", 11)),
                9
            ),
            assign(name("x", 18), int(1), 20),
            Some(assign(name("x", 30), int(2), 32)),
            0
        ))
    );
}

#[test]
fn else_branch_extends_as_far_as_possible() {
    // A branch ends with an expression, so a trailing operator belongs to the
    // branch rather than making the whole `if` an operand.
    assert_eq!(
        parse("if a then b else c + 1"),
        Ok(if_expr(
            read(name("a", 3)),
            read(name("b", 10)),
            Some(op(read(name("c", 17)), Opcode::Add, int(1), 19)),
            0
        ))
    );
}

#[test]
fn test_can_itself_be_an_if() {
    assert_eq!(
        parse("if if a then b else c then d"),
        Ok(if_expr(
            if_expr(
                read(name("a", 6)),
                read(name("b", 13)),
                Some(read(name("c", 20))),
                3
            ),
            read(name("d", 27)),
            None,
            0
        ))
    );
}

#[test]
fn dangling_else_belongs_to_the_nearest_if() {
    assert_eq!(
        parse("if a then if b then c else d"),
        Ok(if_expr(
            read(name("a", 3)),
            if_expr(
                read(name("b", 13)),
                read(name("c", 20)),
                Some(read(name("d", 27))),
                10
            ),
            None,
            0
        ))
    );
}

#[test]
fn each_else_pairs_with_the_nearest_unmatched_if() {
    assert_eq!(
        parse("if a then if b then if c then d else e else f"),
        Ok(if_expr(
            read(name("a", 3)),
            if_expr(
                read(name("b", 13)),
                if_expr(
                    read(name("c", 23)),
                    read(name("d", 30)),
                    Some(read(name("e", 37))),
                    20
                ),
                Some(read(name("f", 44))),
                10
            ),
            None,
            0
        ))
    );
}

#[test]
fn closed_if_in_the_then_branch_leaves_the_else_to_the_outer_if() {
    assert_eq!(
        parse("if a then if b then c else d else e"),
        Ok(if_expr(
            read(name("a", 3)),
            if_expr(
                read(name("b", 13)),
                read(name("c", 20)),
                Some(read(name("d", 27))),
                10
            ),
            Some(read(name("e", 34))),
            0
        ))
    );
}

#[test]
fn else_if_chains_nest_in_the_else_branch() {
    assert_eq!(
        parse("if a then b else if c then d else e"),
        Ok(if_expr(
            read(name("a", 3)),
            read(name("b", 10)),
            Some(if_expr(
                read(name("c", 20)),
                read(name("d", 27)),
                Some(read(name("e", 34))),
                17
            )),
            0
        ))
    );
    // The chain may end open: the last `if` has no `else`.
    assert_eq!(
        parse("if a then b else if c then d"),
        Ok(if_expr(
            read(name("a", 3)),
            read(name("b", 10)),
            Some(if_expr(read(name("c", 20)), read(name("d", 27)), None, 17)),
            0
        ))
    );
}

#[test]
fn dangling_else_reaches_through_an_assignment() {
    // An assignment ending in an open `if` is open, so the `else` goes to the
    // `if` inside the assignment.
    assert_eq!(
        parse("if a then x := if b then c else d"),
        Ok(if_expr(
            read(name("a", 3)),
            assign(
                name("x", 10),
                if_expr(
                    read(name("b", 18)),
                    read(name("c", 25)),
                    Some(read(name("d", 32))),
                    15
                ),
                12
            ),
            None,
            0
        ))
    );
    // An assignment ending in a plain value is closed, so the `else` goes to
    // the outer `if`.
    assert_eq!(
        parse("if a then x := b else c"),
        Ok(if_expr(
            read(name("a", 3)),
            assign(name("x", 10), read(name("b", 15)), 12),
            Some(read(name("c", 22))),
            0
        ))
    );
}

#[test]
fn parentheses_close_an_open_if() {
    assert_eq!(
        parse("if a then (if b then c) else d"),
        Ok(if_expr(
            read(name("a", 3)),
            if_expr(read(name("b", 14)), read(name("c", 21)), None, 11),
            Some(read(name("d", 29))),
            0
        ))
    );
}

#[test]
fn parenthesized_if_can_be_an_operand() {
    assert_eq!(
        parse("(if a then b else c) + 1"),
        Ok(op(
            if_expr(
                read(name("a", 4)),
                read(name("b", 11)),
                Some(read(name("c", 18))),
                1
            ),
            Opcode::Add,
            int(1),
            21
        ))
    );
}

#[test]
fn ifs_can_be_sequence_elements_and_call_arguments() {
    assert_eq!(
        parse("(if a then b; c)"),
        Ok(seq(vec![
            (if_expr(read(name("a", 4)), read(name("b", 11)), None, 1), 1),
            (read(name("c", 14)), 14),
        ]))
    );
    assert_eq!(
        parse("f(if a then b else c, d)"),
        Ok(call(
            "f",
            vec![
                if_expr(
                    read(name("a", 5)),
                    read(name("b", 12)),
                    Some(read(name("c", 19))),
                    2
                ),
                read(name("d", 22)),
            ],
            0
        ))
    );
}

#[test]
fn comments_between_if_tokens_preserve_source_positions() {
    assert_eq!(
        parse("if/*c*/a/*c*/then/*c*/b/*c*/else/*c*/c "),
        Ok(if_expr(
            read(name("a", 7)),
            read(name("b", 22)),
            Some(read(name("c", 37))),
            0
        ))
    );
}

#[test]
fn malformed_ifs_are_rejected() {
    for input in [
        "if",
        "if a",
        "if a then",
        "if then b",
        "if a b",
        "then b",
        "else b",
        "if a else b",
        "if a then b else",
        "if a then b else c else d",
        "if a then b then c",
        "if a then b c",
        "if a then b; c",
    ] {
        assert!(parse(input).is_err(), "{input:?}");
    }
}
