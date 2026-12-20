// SPDX-License-Identifier: LicenseRef-MITNC-1.0

//! Tests of `let`: the three kinds of declaration, the groups of
//! function or type declarations, and their positions.

mod common;
use common::{call, int, name, parse, read, seq};
use tiger_ast::ast::{
    Declaration, Expr, Field, FuncDec, Pos, Ty, TypeDec, VarDec,
};

fn let_expr(decs: Vec<Declaration>, body: Expr, pos: Pos) -> Expr {
    Expr::Let {
        decs,
        body: Box::new(body),
        pos,
    }
}

fn var_dec(
    name: &str,
    type_id: Option<(&str, Pos)>,
    init: Expr,
    pos: Pos,
) -> Declaration {
    Declaration::Var(VarDec {
        name: name.into(),
        escape: true,
        type_id: type_id.map(|(id, pos)| (id.into(), pos)),
        init,
        pos,
    })
}

fn func(
    name: &str,
    params: Vec<Field>,
    return_type: Option<(&str, Pos)>,
    body: Expr,
    pos: Pos,
) -> FuncDec {
    FuncDec {
        name: name.into(),
        params,
        return_type: return_type.map(|(id, pos)| (id.into(), pos)),
        body,
        pos,
    }
}

fn ty(id: &str, value: Ty, pos: Pos) -> TypeDec {
    TypeDec {
        id: id.into(),
        value,
        pos,
    }
}

fn field(name: &str, type_id: &str, pos: Pos) -> Field {
    Field {
        name: name.into(),
        escape: true,
        type_id: type_id.into(),
        pos,
    }
}

#[test]
fn variable_declaration_has_a_name_and_an_initial_value() {
    assert_eq!(
        parse("let var x := 1 in x end"),
        Ok(let_expr(
            vec![var_dec("x", None, int(1), 4)],
            read(name("x", 18)),
            0
        ))
    );
}

#[test]
fn variable_declaration_may_name_its_type() {
    assert_eq!(
        parse("let var x : int := 0 in end"),
        Ok(let_expr(
            vec![var_dec("x", Some(("int", 12)), int(0), 4)],
            seq(vec![]),
            0
        ))
    );
}

#[test]
fn function_declaration_has_parameters_a_result_type_and_a_body() {
    assert_eq!(
        parse("let function f(a: int, b: s): int = a in end"),
        Ok(let_expr(
            vec![Declaration::Function(vec![func(
                "f",
                vec![field("a", "int", 15), field("b", "s", 23)],
                Some(("int", 30)),
                read(name("a", 36)),
                4
            )])],
            seq(vec![]),
            0
        ))
    );
}

#[test]
fn type_declarations_name_an_alias_a_record_or_an_array() {
    // An array type is placed on `array`, not on its element type.
    assert_eq!(
        parse(
            "let type a = int type r = {x: int, y: a} type l = array of r \
             in end"
        ),
        Ok(let_expr(
            vec![Declaration::Type(vec![
                ty("a", Ty::Name("int".into(), 13), 4),
                ty(
                    "r",
                    Ty::Record(vec![
                        field("x", "int", 27),
                        field("y", "a", 35),
                    ]),
                    17
                ),
                ty("l", Ty::Array("r".into(), 50), 41),
            ])],
            seq(vec![]),
            0
        ))
    );
    assert_eq!(
        parse("let type e = {} in end"),
        Ok(let_expr(
            vec![Declaration::Type(vec![ty("e", Ty::Record(vec![]), 4)])],
            seq(vec![]),
            0
        ))
    );
}

#[test]
fn variables_parameters_and_record_fields_start_out_escaping() {
    // Only escape analysis can tell which variables a nested function uses,
    // so until it runs every one is taken to escape.
    assert_eq!(
        parse(
            "let var x := 0 type r = {y: int} function f(a: int) = () \
             in end"
        ),
        Ok(let_expr(
            vec![
                Declaration::Var(VarDec {
                    name: "x".into(),
                    escape: true,
                    type_id: None,
                    init: int(0),
                    pos: 4,
                }),
                Declaration::Type(vec![TypeDec {
                    id: "r".into(),
                    value: Ty::Record(vec![Field {
                        name: "y".into(),
                        escape: true,
                        type_id: "int".into(),
                        pos: 25,
                    }]),
                    pos: 15,
                }]),
                Declaration::Function(vec![FuncDec {
                    name: "f".into(),
                    params: vec![Field {
                        name: "a".into(),
                        escape: true,
                        type_id: "int".into(),
                        pos: 44,
                    }],
                    return_type: None,
                    body: seq(vec![]),
                    pos: 33,
                }]),
            ],
            seq(vec![]),
            0
        ))
    );
}

#[test]
fn each_run_of_adjacent_declarations_of_one_kind_is_one_group() {
    assert_eq!(
        parse(
            "let type a = b var x := 0 function f() = g() function g() = f() \
             type b = int in end"
        ),
        Ok(let_expr(
            vec![
                Declaration::Type(vec![ty("a", Ty::Name("b".into(), 13), 4)]),
                var_dec("x", None, int(0), 15),
                Declaration::Function(vec![
                    func("f", vec![], None, call("g", vec![], 41), 26),
                    func("g", vec![], None, call("f", vec![], 60), 45),
                ]),
                Declaration::Type(vec![ty(
                    "b",
                    Ty::Name("int".into(), 73),
                    64
                )]),
            ],
            seq(vec![]),
            0
        ))
    );
}

#[test]
fn let_body_is_read_like_a_parenthesized_sequence() {
    // No expression is an empty sequence, one is itself, and several are a
    // sequence of their starts.
    assert_eq!(parse("let in end"), Ok(let_expr(vec![], seq(vec![]), 0)));
    assert_eq!(
        parse("let in a end"),
        Ok(let_expr(vec![], read(name("a", 7)), 0))
    );
    assert_eq!(
        parse("let in a; b end"),
        Ok(let_expr(
            vec![],
            seq(vec![(read(name("a", 7)), 7), (read(name("b", 10)), 10)]),
            0
        ))
    );
    assert_eq!(
        parse("(let in end; let in 1 end; let var x := 1 in x; x end)"),
        Ok(seq(vec![
            (let_expr(vec![], seq(vec![]), 1), 1),
            (let_expr(vec![], int(1), 13), 13),
            (
                let_expr(
                    vec![var_dec("x", None, int(1), 31)],
                    seq(vec![
                        (read(name("x", 45)), 45),
                        (read(name("x", 48)), 48),
                    ]),
                    27
                ),
                27
            ),
        ]))
    );
}

#[test]
fn malformed_declarations_and_lets_are_rejected() {
    for input in [
        "let in",
        "let var x := 1 end",
        "let var x in end",
        "let var := 1 in end",
        "let type a in end",
        "let type a = in end",
        "let function f = 1 in end",
        "let function f() in end",
        "let x := 1 in end",
        "let in a; end",
    ] {
        assert!(parse(input).is_err(), "{input:?}");
    }
}
