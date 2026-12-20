// SPDX-License-Identifier: LicenseRef-MITNC-1.0

use std::fs;
use std::path::{Path, PathBuf};

use tiger_ast::ast::{Declaration, Expr, Var};
use tiger_ast::{lexer::Lexer, tiger::ExpParser};
use tiger_semant::find_escapes;

fn parse(source: &str) -> Expr {
    ExpParser::new()
        .parse(Lexer::new(source))
        .unwrap_or_else(|error| panic!("{source}\n{error}"))
}

/// Every variable, parameter, and loop variable of `source` with its flag
/// after escape analysis, in source order.
fn escapes(source: &str) -> Vec<(String, bool)> {
    let mut program = parse(source);
    find_escapes(&mut program);
    let mut found = vec![];
    collect(&program, &mut found);
    found
}

fn expect(source: &str, expected: &[(&str, bool)]) {
    let expected = expected
        .iter()
        .map(|&(name, escape)| (name.to_owned(), escape))
        .collect::<Vec<_>>();
    assert_eq!(escapes(source), expected, "{source}");
}

fn collect(expr: &Expr, found: &mut Vec<(String, bool)>) {
    match expr {
        Expr::Nil | Expr::Int(_) | Expr::Str(..) | Expr::Break(_) => {}
        Expr::Var(var) => collect_var(var, found),
        Expr::Call { args, .. } => {
            args.iter().for_each(|arg| collect(arg, found));
        }
        Expr::Assign { var, value, .. } => {
            collect_var(var, found);
            collect(value, found);
        }
        Expr::Record { fields, .. } => {
            fields.iter().for_each(|field| collect(&field.value, found));
        }
        Expr::Seq(items) => {
            items.iter().for_each(|(expr, _)| collect(expr, found));
        }
        Expr::Array { size, init, .. } => {
            collect(size, found);
            collect(init, found);
        }
        Expr::Op { left, right, .. } => {
            collect(left, found);
            collect(right, found);
        }
        Expr::If {
            test,
            then_clause,
            else_clause,
            ..
        } => {
            collect(test, found);
            collect(then_clause, found);
            if let Some(expr) = else_clause {
                collect(expr, found);
            }
        }
        Expr::While { test, body, .. } => {
            collect(test, found);
            collect(body, found);
        }
        Expr::For {
            iter_id,
            escape,
            iter_init,
            iter_end,
            body,
            ..
        } => {
            found.push((iter_id.clone(), *escape));
            collect(iter_init, found);
            collect(iter_end, found);
            collect(body, found);
        }
        Expr::Let { decs, body, .. } => {
            for dec in decs {
                match dec {
                    Declaration::Var(var) => {
                        found.push((var.name.clone(), var.escape));
                        collect(&var.init, found);
                    }
                    Declaration::Function(decs) => {
                        for dec in decs {
                            for param in &dec.params {
                                found.push((param.name.clone(), param.escape));
                            }
                            collect(&dec.body, found);
                        }
                    }
                    Declaration::Type(_) => {}
                }
            }
            collect(body, found);
        }
    }
}

fn collect_var(var: &Var, found: &mut Vec<(String, bool)>) {
    match var {
        Var::Simple(..) => {}
        Var::Field(base, ..) => collect_var(base, found),
        Var::Subscript(base, index, _) => {
            collect_var(base, found);
            collect(index, found);
        }
    }
}

#[test]
fn uses_within_the_declaring_function_do_not_escape() {
    // The parser starts every flag out true.
    expect(
        "let var x := 1 in let var y := x in \
         for i := 0 to y do (x := i; let var z := i in x := z end) end end",
        &[("x", false), ("y", false), ("i", false), ("z", false)],
    );
    expect(
        "let function f(a:int) : int = \
         let var b := a in while b do b := a; b end in f(1) end",
        &[("a", false), ("b", false)],
    );
}

#[test]
fn reads_assignments_and_lvalue_bases_in_a_nested_function_escape() {
    expect(
        "let var x := 1 var y := 2 function f() : int = x in f() + y end",
        &[("x", true), ("y", false)],
    );
    expect(
        "let type a = array of int type r = {f:int} \
         var arr := a[2] of 0 var rec := r{f=1} var i := 0 var n := 0 \
         function f() = (arr[i] := rec.f; n := 2) in f() end",
        &[("arr", true), ("rec", true), ("i", true), ("n", true)],
    );
}

#[test]
fn parameters_and_loop_variables_escape_only_into_deeper_functions() {
    expect(
        "let function f(a:int, b:int) : int = \
         let function g() : int = a in g() + b end in f(1, 2) end",
        &[("a", true), ("b", false)],
    );
    expect(
        "for i := 0 to 2 do for j := 0 to i do \
         let function f() : int = i in () end",
        &[("i", true), ("j", false)],
    );
}

#[test]
fn a_use_any_number_of_functions_deeper_escapes() {
    expect(
        "let var x := 0 function f() = \
         let var y := 0 var z := 0 function g() = (x := 1; y := 2) \
         in g(); z := x end in f() end",
        &[("x", true), ("y", true), ("z", false)],
    );
}

#[test]
fn a_use_marks_only_the_innermost_declaration_of_its_name() {
    expect(
        "let var x := 0 function f(x:int) : int = x in f(x) end",
        &[("x", false), ("x", false)],
    );
    expect(
        "let var x := 0 function f() : int = let var x := 1 in x end \
         in f() + x end",
        &[("x", false), ("x", false)],
    );
    // Both declarations are in one let; only the later one is captured.
    expect(
        "let var x := 0 var x := 1 function f() : int = x in f() end",
        &[("x", false), ("x", true)],
    );
}

#[test]
fn a_use_outside_a_declarations_scope_marks_the_outer_one() {
    // An initializer sees the previous binding of its variable's name.
    expect(
        "let var x := 0 function f() : int = let var x := x in x end \
         in f() end",
        &[("x", true), ("x", false)],
    );
    expect(
        "let var x := 0 function f() : int = \
         (let var x := 1 in () end; x) in f() end",
        &[("x", true), ("x", false)],
    );
    // A function only sees the variables declared before it.
    expect(
        "let var x := 0 function f() : int = x var x := 1 in f() + x end",
        &[("x", true), ("x", false)],
    );
    expect(
        "let function f() = for i := 0 to 1 do () in \
         for i := 0 to 1 do let function g() : int = i in () end end",
        &[("i", false), ("i", true)],
    );
}

#[test]
fn undefined_names_are_ignored() {
    expect(
        "let function f() : int = y + g() var y := 0 in y end",
        &[("y", false)],
    );
}

#[test]
fn permutations_capture_their_arrays_but_not_their_loop_variables() {
    let fixtures = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures");
    let path = fixtures.join("sml/programs/permutations.tig");
    expect(
        &fs::read_to_string(path).unwrap(),
        &[
            ("N", true),
            ("used", true),
            ("chosen", true),
            ("i", false),
            ("k", false),
            ("c", false),
        ],
    );
}

fn tiger_sources(dir: &Path, paths: &mut Vec<PathBuf>) {
    for entry in fs::read_dir(dir).unwrap() {
        let path = entry.unwrap().path();
        if path.is_dir() {
            tiger_sources(&path, paths);
        } else if path.extension().is_some_and(|ext| ext == "tig") {
            paths.push(path);
        }
    }
}

#[test]
fn analysis_depends_only_on_the_program_and_not_on_earlier_flags() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let mut paths = vec![];
    tiger_sources(&root.join("../testcases"), &mut paths);
    tiger_sources(&root.join("tests/fixtures/sml"), &mut paths);
    paths.sort();
    let mut analyzed = 0;
    for path in paths {
        let source = fs::read_to_string(&path).unwrap();
        // One fixture is a syntax error.
        let Ok(mut program) = ExpParser::new().parse(Lexer::new(&source))
        else {
            continue;
        };
        find_escapes(&mut program);
        let once = program.clone();
        find_escapes(&mut program);
        assert_eq!(program, once, "{}", path.display());
        analyzed += 1;
    }
    assert_eq!(analyzed, 12 + 74);
}
