// SPDX-License-Identifier: LicenseRef-MITNC-1.0

use std::fs;
use std::path::{Path, PathBuf};

use tiger_ast::{lexer::Lexer, tiger::ExpParser};
use tiger_semant::diagnostic::{
    DiagnosticKind as Kind, DuplicateKind, Severity,
};
use tiger_semant::types::{Type, TypeId};
use tiger_semant::{CheckReport, check};

fn check_source(source: &str) -> CheckReport {
    let program = ExpParser::new()
        .parse(Lexer::new(source))
        .unwrap_or_else(|error| panic!("{source}\n{error}"));
    check(&program)
}

fn accepts(source: &str, expected: TypeId) {
    let report = check_source(source);
    let ty = report
        .result
        .as_ref()
        .unwrap_or_else(|error| panic!("{source}\n{}", error.render(source)));
    assert_eq!(report.types.actual(*ty), expected, "{source}");
}

fn error(source: &str) -> Kind {
    check_source(source).result.unwrap_err().kind
}

#[test]
fn primitive_expressions_and_unparenthesized_control_operands_have_types() {
    for source in [
        "1 + if 1 then 2 else 3",
        "1 + let in 2 end",
        "let in 2 end + 1",
        "-if 1 then 2 else 3",
        "1 & 2 | 3",
        r#""a" < "b""#,
    ] {
        accepts(source, TypeId::INT);
    }
    accepts("nil", TypeId::NIL);
    accepts("()", TypeId::UNIT);
    accepts("let in end", TypeId::UNIT);
    accepts(r#""text""#, TypeId::STRING);
    for source in [
        "1 + if 1 then ()",
        "1 + while 1 do ()",
        "1 + for i := 0 to 1 do ()",
    ] {
        assert!(matches!(error(source), Kind::InvalidOperands { .. }));
    }
}

#[test]
fn all_ten_standard_library_functions_have_their_reference_signatures() {
    for (source, ty) in [
        (r#"print("x")"#, TypeId::UNIT),
        ("flush()", TypeId::UNIT),
        ("getchar()", TypeId::STRING),
        (r#"ord("x")"#, TypeId::INT),
        ("chr(65)", TypeId::STRING),
        (r#"size("x")"#, TypeId::INT),
        (r#"substring("abc",0,1)"#, TypeId::STRING),
        (r#"concat("a","b")"#, TypeId::STRING),
        ("not(0)", TypeId::INT),
        ("exit(0)", TypeId::UNIT),
    ] {
        accepts(source, ty);
    }
}

#[test]
fn aliases_keep_record_identity_but_separate_declarations_do_not() {
    accepts(
        "let type r = {x:int} type alias = r \
         var a := r{x=1} var b:alias := a in a=b end",
        TypeId::INT,
    );
    for source in [
        "let type a = {} type b = {} var x := a{} in x=b{} end",
        "let type a = array of int type b = array of int \
         var x := a[1] of 0 in x=b[1] of 0 end",
    ] {
        assert!(matches!(error(source), Kind::InvalidOperands { .. }));
    }
    assert!(matches!(
        error(
            "let type r = {} var x := r{} in \
               let type r = {} in x := r{} end end"
        ),
        Kind::TypeMismatch { .. }
    ));
}

#[test]
fn nil_is_compatible_only_with_records_and_requires_an_inferred_context() {
    accepts(
        "let type r = {} var x:r := nil in (x=nil) & (nil=x) end",
        TypeId::INT,
    );
    let report = check_source(
        "let type r = {} var x:r := nil in \
         if x=nil then nil else r{} end",
    );
    let ty = *report.result.as_ref().unwrap();
    assert!(matches!(
        report.types.get(report.types.actual(ty)),
        Type::Record(_)
    ));
    assert_eq!(error("let var x := nil in x end"), Kind::AmbiguousNil);
    for source in [
        "nil = nil",
        "nil = 1",
        "let type a = array of int var x := a[1] of 0 in x=nil end",
    ] {
        assert!(matches!(error(source), Kind::InvalidOperands { .. }));
    }
}

#[test]
fn recursive_records_and_arrays_are_legal_but_pure_alias_cycles_are_not() {
    for source in [
        "let type list = {head:int,tail:list} \
         var x:list := nil in x := list{head=1,tail=x} end",
        "let type a = array of a in () end",
        "let type a = b type b = {next:a} in () end",
    ] {
        accepts(source, TypeId::UNIT);
    }
    for source in [
        "let type a = a in () end",
        "let type a = b type b = a in () end",
        "let type a = b type b = c type c = b in () end",
    ] {
        assert!(matches!(error(source), Kind::IllegalTypeCycle(_)));
    }
}

#[test]
fn alias_budget_counts_only_headers_in_the_current_declaration_group() {
    for source in [
        // A maximal acyclic chain within one group must reach its last header.
        "let type a = b type b = c type c = int \
         var x:a := 1 in x end",
        // This group's single header points to a longer, already checked chain.
        "let type a = int type b = a type c = b \
         var separator := 0 type d = c var x:d := 1 in x end",
        // Group membership uses type identity, including shadowed names.
        "let type a = int type b = a var separator := 0 \
         type a = b var x:a := 1 in x end",
    ] {
        accepts(source, TypeId::INT);
    }
    // The budget must also detect a short cycle after an acyclic prefix.
    let report = check_source("let type a = b type b = c type c = b in () end");
    assert_eq!(
        report.result.unwrap_err().kind,
        Kind::IllegalTypeCycle("b".into())
    );
}

#[test]
fn types_and_values_have_separate_namespaces_and_lexical_scopes() {
    accepts("let type x = int var x:x := 1 in x end", TypeId::INT);
    accepts(
        "let var x := 1 var x := x+1 in \
         (let var x := \"inner\" in print(x) end; x) end",
        TypeId::INT,
    );
    accepts(
        "let var f := 1 function f():int = 2 in f() end",
        TypeId::INT,
    );
    accepts("let function f():int = 1 var f := 2 in f end", TypeId::INT);
    assert!(matches!(
        error("let var x := x in x end"),
        Kind::UndefinedVariable(_)
    ));
    assert!(matches!(
        error("(let var x := 1 in () end; x)"),
        Kind::UndefinedVariable(_)
    ));
    assert!(matches!(
        error("let var x:later := 0 type later = int in x end"),
        Kind::UndefinedVariableType(_)
    ));
}

#[test]
fn functions_support_mutual_recursion_within_one_group_only() {
    accepts(
        "let function even(n:int):int = if n=0 then 1 else odd(n-1) \
         function odd(n:int):int = if n=0 then 0 else even(n-1) \
         in even(4) end",
        TypeId::INT,
    );
    assert!(matches!(
        error(
            "let function f():int = g() var separator := 0 \
               function g():int = 1 in f() end"
        ),
        Kind::UndefinedFunction(_)
    ));
    assert!(matches!(
        error("let function f() = 1 in () end"),
        Kind::ProcedureBodyMismatch(_)
    ));
    assert!(matches!(
        error("let function f():int = \"x\" in () end"),
        Kind::FunctionBodyMismatch { .. }
    ));
    assert!(matches!(
        error(
            "let function f(x:int) = () function g() = print(x) \
               in () end"
        ),
        Kind::UndefinedVariable(_)
    ));
}

#[test]
fn duplicate_names_are_rejected_at_the_second_occurrence() {
    for (source, name, kind) in [
        (
            "let type a = int type a = string in () end",
            "a",
            DuplicateKind::Type,
        ),
        (
            "let function f() = () function f() = () in () end",
            "f",
            DuplicateKind::Function,
        ),
        (
            "let function f(x:int,x:int) = () in () end",
            "x",
            DuplicateKind::Parameter,
        ),
        (
            "let type r = {x:int,x:string} in () end",
            "x",
            DuplicateKind::Field,
        ),
    ] {
        let report = check_source(source);
        let error = report.result.unwrap_err();
        assert_eq!(
            error.kind,
            Kind::Duplicate {
                kind,
                name: name.into()
            }
        );
        let token = match kind {
            DuplicateKind::Type => "type",
            DuplicateKind::Function => "function",
            DuplicateKind::Parameter | DuplicateKind::Field => name,
        };
        assert_eq!(error.pos, source.rfind(token).unwrap());
    }
}

#[test]
fn for_variable_is_read_only_and_scoped_only_over_its_body() {
    accepts(
        "let var i := 10 in (for i := i to i+1 do (); i) end",
        TypeId::INT,
    );
    accepts(
        "for i := 0 to 1 do let var i := 0 in i := 1 end",
        TypeId::UNIT,
    );
    accepts(
        "for i := 0 to 1 do let function f(i:int) = i := 0 \
         in f(i) end",
        TypeId::UNIT,
    );
    for source in [
        "for i := 0 to 1 do i := 1",
        "for i := 0 to 1 do let function f() = i := 1 in f() end",
    ] {
        assert_eq!(error(source), Kind::CannotAssignLoopVariable("i".into()));
    }
    assert!(matches!(
        error("for i := i to 1 do ()"),
        Kind::UndefinedVariable(_)
    ));
    assert!(matches!(
        error("(for i := 0 to 1 do (); i)"),
        Kind::UndefinedVariable(_)
    ));
}

#[test]
fn break_targets_do_not_cross_function_boundaries_or_leak_outside_loops() {
    for source in [
        "while 1 do break",
        "while 1 do let function f() = while 1 do break in f() end",
        // A break in an inner loop's test still sees the outer loop.
        "while 1 do while break do ()",
    ] {
        accepts(source, TypeId::UNIT);
    }
    for source in [
        "break",
        "while break do ()",
        "for i := 0 to break do ()",
        "(while 1 do (); break)",
        "while 1 do let function f() = break in f() end",
    ] {
        assert_eq!(error(source), Kind::BreakOutsideLoop);
    }
}

#[test]
fn record_fields_are_checked_in_declared_order() {
    assert!(matches!(
        error("let type r = {x:int,y:int} in r{y=1,x=2} end"),
        Kind::UnexpectedField { .. }
    ));
    assert!(matches!(
        error("let type r = {x:int,y:int} in r{x=1} end"),
        Kind::RecordFieldCount { .. }
    ));
    assert!(matches!(
        error("let type r = {x:int} in r{x=1,y=2} end"),
        Kind::RecordFieldCount { .. }
    ));
}

#[test]
fn warning_order_and_the_first_error_are_preserved() {
    let source = "let var x := () in (1; \"s\"; 1+\"bad\"; missing) end";
    let report = check_source(source);
    let diagnostics = report.diagnostics().collect::<Vec<_>>();
    assert_eq!(diagnostics.len(), 4);
    assert!(matches!(diagnostics[0].kind, Kind::UnitVariable(_)));
    assert!(matches!(
        diagnostics[1].kind,
        Kind::DroppedValue(TypeId::INT)
    ));
    assert!(matches!(
        diagnostics[2].kind,
        Kind::DroppedValue(TypeId::STRING)
    ));
    assert!(matches!(diagnostics[3].kind, Kind::InvalidOperands { .. }));
    assert_eq!(diagnostics[0].severity(), Severity::Warning);
    assert_eq!(diagnostics[3].severity(), Severity::Error);
    // Diagnostics still have a valid type context after checking aborts.
    assert!(matches!(report.types.get(TypeId::STRING), Type::String));
}

#[test]
fn argument_and_array_initializer_errors_precede_outer_type_mismatches() {
    assert!(matches!(
        error("print(1, missing)"),
        Kind::UndefinedVariable(_)
    ));
    assert!(matches!(
        error("let type a = array of int in a[\"bad\"] of missing end"),
        Kind::UndefinedVariable(_)
    ));
    assert!(matches!(
        error("let type r = {x:int} in r{wrong=missing} end"),
        Kind::UnexpectedField { .. }
    ));
    assert!(matches!(
        error("let type r = {x:int} in r{x=\"bad\",extra=missing} end"),
        Kind::TypeMismatch { .. }
    ));
    assert!(matches!(
        error("let type r = {} in r{extra=missing} end"),
        Kind::RecordFieldCount { .. }
    ));
}

#[test]
fn returned_type_store_keeps_local_recursive_definitions_alive() {
    let report = check_source("let type r = {next:r} var x:r := nil in x end");
    let ty = *report.result.as_ref().unwrap();
    let actual = report.types.actual(ty);
    let Type::Record(fields) = report.types.get(actual) else {
        panic!("expected record type");
    };
    assert_eq!(fields.len(), 1);
    assert_eq!(fields[0].0, "next");
    assert!(report.types.same(fields[0].1, ty));
}

#[test]
fn diagnostics_use_byte_positions_and_support_crlf() {
    let source = "/* é */\r\n  1 + \"x\"";
    let report = check_source(source);
    let diagnostic = report.result.as_ref().unwrap_err();
    assert_eq!(diagnostic.pos, source.find('+').unwrap());
    assert_eq!(diagnostic.render(source), "2.5:error:type mismatch");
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
fn existing_workspace_programs_type_check() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../testcases");
    let mut paths = vec![];
    tiger_sources(&root, &mut paths);
    assert!(!paths.is_empty());
    paths.sort();
    let mut failures = vec![];
    for path in paths {
        let source = fs::read_to_string(&path).unwrap();
        let report = check_source(&source);
        if let Err(error) = &report.result {
            failures.push(format!(
                "{}: {}",
                path.display(),
                error.render(&source)
            ));
        }
    }
    assert!(failures.is_empty(), "\n{}", failures.join("\n"));
}
