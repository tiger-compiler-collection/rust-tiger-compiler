// SPDX-License-Identifier: LicenseRef-MITNC-1.0

//! Tests of variables, chains of fields and subscripts, assignment
//! targets, and array creation, which starts like a subscript.

mod common;
use common::{
    assign, call, field, if_expr, int, name, op, or, parse, read, seq,
    subscript,
};
use tiger_ast::ast::{Expr, Opcode, Pos};

fn array(type_id: &str, size: Expr, init: Expr, pos: Pos) -> Expr {
    Expr::Array {
        type_id: type_id.into(),
        size: Box::new(size),
        init: Box::new(init),
        pos,
    }
}

#[test]
fn names_are_variable_expressions() {
    for input in ["x", "value_2", "nil_value"] {
        assert_eq!(parse(input), Ok(read(name(input, 0))));
    }
    assert_eq!(parse("  x /* c */"), Ok(read(name("x", 2))));
}

#[test]
fn fields_and_subscripts_preserve_their_base() {
    assert_eq!(parse("a.b"), Ok(read(field(name("a", 0), "b", 0))));
    assert_eq!(parse("a[2]"), Ok(read(subscript(name("a", 0), int(2), 0))));
}

#[test]
fn every_layer_of_an_lvalue_is_placed_on_its_first_name() {
    let base = field(name("a", 2), "b", 2);
    let index = subscript(base, read(name("i", 6)), 2);
    assert_eq!(parse("  a.b[i].c"), Ok(read(field(index, "c", 2))));
}

#[test]
fn mixed_accesses_nest_from_left_to_right() {
    let index = subscript(field(name("a", 0), "b", 0), int(2), 0);
    let index = subscript(field(index, "c", 0), int(3), 0);
    assert_eq!(parse("a.b[2].c[3]"), Ok(read(index)));
    let index = subscript(name("a", 0), int(1), 0);
    assert_eq!(parse("a[1][2]"), Ok(read(subscript(index, int(2), 0))));
}

#[test]
fn subscript_accepts_a_binary_expression() {
    assert_eq!(
        parse("a[i + 1]"),
        Ok(read(subscript(
            name("a", 0),
            op(read(name("i", 2)), Opcode::Add, int(1), 4),
            0
        )))
    );
}

#[test]
fn assignments_accept_each_kind_of_lvalue() {
    assert_eq!(parse("x := 1"), Ok(assign(name("x", 0), int(1), 2)));
    let target = field(name("a", 0), "b", 0);
    assert_eq!(parse("a.b := 1"), Ok(assign(target, int(1), 4)));
    let target = subscript(name("a", 0), int(0), 0);
    assert_eq!(parse("a[0] := 1"), Ok(assign(target, int(1), 5)));
}

#[test]
fn assignment_binds_below_binary_operators_and_associates_right() {
    assert_eq!(
        parse("x := 1 | 2"),
        Ok(assign(name("x", 0), or(int(1), int(2), 7), 2))
    );
    assert_eq!(
        parse("x := y := 1"),
        Ok(assign(name("x", 0), assign(name("y", 5), int(1), 7), 2))
    );
}

#[test]
fn calls_and_variable_reads_remain_distinct() {
    assert_eq!(parse("f()"), Ok(call("f", vec![], 0)));
    assert_eq!(
        parse("f(x, y := 1)"),
        Ok(call(
            "f",
            vec![read(name("x", 2)), assign(name("y", 5), int(1), 7)],
            0
        ))
    );
}

#[test]
fn subscript_accepts_assignments_and_ifs_without_parentheses() {
    // `]` closes the index, so nothing inside it can be cut short.
    assert_eq!(
        parse("a[i := 1]"),
        Ok(read(subscript(
            name("a", 0),
            assign(name("i", 2), int(1), 4),
            0
        )))
    );
    assert_eq!(
        parse("a[if c then 1 else 2]"),
        Ok(read(subscript(
            name("a", 0),
            if_expr(read(name("c", 5)), int(1), Some(int(2)), 2),
            0
        )))
    );
    assert_eq!(
        parse("a[if c then 1]"),
        Ok(read(subscript(
            name("a", 0),
            if_expr(read(name("c", 5)), int(1), None, 2),
            0
        )))
    );
    assert_eq!(
        parse("a[(i := 1)]"),
        Ok(read(subscript(
            name("a", 0),
            assign(name("i", 3), int(1), 5),
            0
        )))
    );
}

#[test]
fn array_creation_is_placed_on_its_type_name() {
    assert_eq!(
        parse(" t[n + 1] of a[n]"),
        Ok(array(
            "t",
            op(read(name("n", 3)), Opcode::Add, int(1), 5),
            read(subscript(name("a", 13), read(name("n", 15)), 13)),
            1
        ))
    );
    assert_eq!(
        parse("x := t[n] of 0"),
        Ok(assign(
            name("x", 0),
            array("t", read(name("n", 7)), int(0), 5),
            2
        ))
    );
}

#[test]
fn array_initial_value_extends_as_far_as_possible() {
    assert_eq!(
        parse("t[n] of a + b"),
        Ok(array(
            "t",
            read(name("n", 2)),
            op(read(name("a", 8)), Opcode::Add, read(name("b", 12)), 10),
            0
        ))
    );
}

#[test]
fn a_subscript_prefix_is_an_array_creation_only_when_of_follows() {
    let a_b_i = |at: Pos, i: Pos| {
        subscript(field(name("a", at), "b", at), read(name("i", i)), at)
    };
    assert_eq!(
        parse(
            "(a[i]; a[i][j]; a.b; a.b.c; a.b[i].c; t[n] of v; a.b[i].c := 1)"
        ),
        Ok(seq(vec![
            (read(subscript(name("a", 1), read(name("i", 3)), 1)), 1),
            (
                read(subscript(
                    subscript(name("a", 7), read(name("i", 9)), 7),
                    read(name("j", 12)),
                    7
                )),
                7
            ),
            (read(field(name("a", 16), "b", 16)), 16),
            (read(field(field(name("a", 21), "b", 21), "c", 21)), 21),
            (read(field(a_b_i(28, 32), "c", 28)), 28),
            (array("t", read(name("n", 40)), read(name("v", 46)), 38), 38),
            (assign(field(a_b_i(49, 53), "c", 49), int(1), 58), 49),
        ]))
    );
}

#[test]
fn non_lvalues_cannot_be_assignment_targets() {
    for input in [
        "1 := 2",
        "nil := 2",
        "\"x\" := 2",
        "f() := 2",
        "(x) := 2",
        "(x + y) := 2",
        "(-x) := 2",
        "() := 2",
    ] {
        assert!(parse(input).is_err(), "{input}");
    }
}

#[test]
fn incomplete_accesses_and_assignments_are_rejected() {
    for input in [
        "a.", "a.1", "a[]", "a[1", "a[1,2]", "x :=", ":= 1", "f().x", "f()[0]",
        "a.(b)", "f(1,)",
    ] {
        assert!(parse(input).is_err(), "{input}");
    }
}
