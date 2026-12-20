// SPDX-License-Identifier: LicenseRef-MITNC-1.0

//! Tests of sequences in parentheses: grouping, nesting, and the end
//! of an expression.

mod common;
use common::{assign, call, int, name, op, parse, read, seq};
use tiger_ast::ast::{Expr, Opcode};

#[test]
fn empty_parentheses_produce_an_empty_sequence() {
    assert_eq!(parse(" () "), Ok(seq(vec![])));
    assert_eq!(parse("(/* c */)"), Ok(seq(vec![])));
}

#[test]
fn single_parenthesized_expression_is_its_inner_node() {
    assert_eq!(parse("((42))"), Ok(int(42)));
    assert_eq!(parse("((x))"), Ok(read(name("x", 2))));
}

#[test]
fn multiple_expressions_produce_a_sequence_of_their_starts() {
    assert_eq!(
        parse("(1; nil; \"x\")"),
        Ok(seq(vec![
            (int(1), 1),
            (Expr::Nil, 4),
            (Expr::Str(b"x".to_vec(), 9), 9),
        ]))
    );
    assert_eq!(
        parse("((); 1)"),
        Ok(seq(vec![(seq(vec![]), 1), (int(1), 5)]))
    );
}

#[test]
fn sequence_items_keep_their_own_start_not_their_nodes_position() {
    // The `+` is where the operation is placed, but the item starts at `a`;
    // `(c)` is `c` itself, but the item starts at its `(`.
    assert_eq!(
        parse("(a + b; (c))"),
        Ok(seq(vec![
            (
                op(read(name("a", 1)), Opcode::Add, read(name("b", 5)), 3),
                1
            ),
            (read(name("c", 9)), 8),
        ]))
    );
}

#[test]
fn parentheses_around_one_expression_vanish_at_any_depth() {
    assert_eq!(
        parse("((); (1); ((2)); (3; 4))"),
        Ok(seq(vec![
            (seq(vec![]), 1),
            (int(1), 5),
            (int(2), 10),
            (seq(vec![(int(3), 18), (int(4), 21)]), 17),
        ]))
    );
}

#[test]
fn nested_sequences_preserve_order_and_structure() {
    assert_eq!(
        parse("(1; (2; 3); 4)"),
        Ok(seq(vec![
            (int(1), 1),
            (seq(vec![(int(2), 5), (int(3), 8)]), 4),
            (int(4), 12),
        ]))
    );
}

#[test]
fn sequence_elements_accept_assignments_calls_and_binary_expressions() {
    assert_eq!(
        parse("(x := 1; f(); x + 2)"),
        Ok(seq(vec![
            (assign(name("x", 1), int(1), 3), 1),
            (call("f", vec![], 9), 9),
            (op(read(name("x", 14)), Opcode::Add, int(2), 16), 14),
        ]))
    );
}

#[test]
fn sequence_can_be_an_operand_or_a_call_argument() {
    assert_eq!(
        parse("(1; 2) + 3"),
        Ok(op(
            seq(vec![(int(1), 1), (int(2), 4)]),
            Opcode::Add,
            int(3),
            7
        ))
    );
    assert_eq!(
        parse("f((1; 2), 3)"),
        Ok(call(
            "f",
            vec![seq(vec![(int(1), 3), (int(2), 6)]), int(3)],
            0
        ))
    );
}

#[test]
fn comments_do_not_change_sequence_boundaries() {
    assert_eq!(
        parse(" /*x*/ (1;/*y*/2) "),
        Ok(seq(vec![(int(1), 8), (int(2), 15)]))
    );
}

#[test]
fn sequences_require_parentheses_and_nonempty_elements() {
    for input in [
        "",
        "/* empty */",
        "1; 2",
        ";",
        "(1;)",
        "(;1)",
        "(1;;2)",
        "(1,2)",
        "(1",
        "1)",
        "f(1; 2)",
        "1 +",
        "(1 +; 2)",
    ] {
        assert!(parse(input).is_err(), "{input:?}");
    }
}
