// SPDX-License-Identifier: LicenseRef-MITNC-1.0

//! Tests of record creation: the field initializers (`name = exp`) and
//! their positions.

mod common;
use common::{assign, call, int, name, op, parse, read, seq};
use tiger_ast::ast::{Entry, Expr, Opcode, Pos};

fn record(type_id: &str, fields: Vec<(&str, Expr, Pos)>, pos: Pos) -> Expr {
    Expr::Record {
        type_id: type_id.into(),
        fields: fields
            .into_iter()
            .map(|(id, value, pos)| Entry {
                id: id.into(),
                value,
                pos,
            })
            .collect(),
        pos,
    }
}

#[test]
fn empty_record_has_a_type_name_and_no_fields() {
    assert_eq!(parse("point{}"), Ok(record("point", vec![], 0)));
    assert_eq!(
        parse(" point { /* empty */ } "),
        Ok(record("point", vec![], 1))
    );
}

#[test]
fn field_initializers_preserve_names_order_values_and_positions() {
    assert_eq!(
        parse("point{x=1}"),
        Ok(record("point", vec![("x", int(1), 6)], 0))
    );
    assert_eq!(
        parse("point{x=1,y=2}"),
        Ok(record(
            "point",
            vec![("x", int(1), 6), ("y", int(2), 10)],
            0
        ))
    );
}

#[test]
fn fields_accept_expressions_and_equality_is_not_a_field_separator() {
    assert_eq!(
        parse("r{x=1+2,y=3=4}"),
        Ok(record(
            "r",
            vec![
                ("x", op(int(1), Opcode::Add, int(2), 5), 2),
                ("y", op(int(3), Opcode::Eq, int(4), 11), 8),
            ],
            0
        ))
    );
}

#[test]
fn fields_accept_assignments_and_parenthesized_sequences() {
    assert_eq!(
        parse("r{x=a:=1,y=(2;3)}"),
        Ok(record(
            "r",
            vec![
                ("x", assign(name("a", 4), int(1), 5), 2),
                ("y", seq(vec![(int(2), 12), (int(3), 14)]), 9),
            ],
            0
        ))
    );
}

#[test]
fn nested_records_and_call_arguments_keep_their_own_commas() {
    assert_eq!(
        parse("r{x=s{y=1,z=2},w=f(3,4)}"),
        Ok(record(
            "r",
            vec![
                (
                    "x",
                    record("s", vec![("y", int(1), 6), ("z", int(2), 10)], 4),
                    2
                ),
                ("w", call("f", vec![int(3), int(4)], 17), 15),
            ],
            0
        ))
    );
}

#[test]
fn record_can_be_an_assignment_value_and_sequence_element() {
    assert_eq!(
        parse("(a:=r{x=1};a)"),
        Ok(seq(vec![
            (
                assign(name("a", 1), record("r", vec![("x", int(1), 6)], 4), 2),
                1
            ),
            (read(name("a", 11)), 11),
        ]))
    );
    assert_eq!(
        parse("(r{a = 1, b = nil, c = s{}}; nil)"),
        Ok(seq(vec![
            (
                record(
                    "r",
                    vec![
                        ("a", int(1), 3),
                        ("b", Expr::Nil, 10),
                        ("c", record("s", vec![], 23), 19),
                    ],
                    1
                ),
                1
            ),
            (Expr::Nil, 29),
        ]))
    );
}

#[test]
fn comments_between_record_tokens_preserve_source_positions() {
    assert_eq!(
        parse(" r/*c*/{x/*c*/=/*c*/1} "),
        Ok(record("r", vec![("x", int(1), 8)], 1))
    );
}

#[test]
fn duplicate_fields_are_preserved_for_semantic_analysis() {
    // Parsing does not resolve record types or validate their field sets.
    assert_eq!(
        parse("r{x=1,x=2}"),
        Ok(record("r", vec![("x", int(1), 2), ("x", int(2), 6)], 0))
    );
}

#[test]
fn malformed_records_and_type_declaration_syntax_are_rejected() {
    for input in [
        "{}",
        "r{",
        "r{x}",
        "r{x=}",
        "r{=1}",
        "r{1=2}",
        "r{x: int}",
        "r{x:=1}",
        "r{x=1;y=2}",
        "r{x=1,}",
        "r{,x=1}",
        "r{x=1,,y=2}",
        "r{x=1 y=2}",
        "r{x=1",
        "r{x=1}}",
        "r{x=1;2}",
        "r{} := 1",
        "r{}.x",
    ] {
        assert!(parse(input).is_err(), "{input:?}");
    }
}
