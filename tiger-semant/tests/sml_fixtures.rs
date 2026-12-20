// SPDX-License-Identifier: LicenseRef-MITNC-1.0

use std::fs;
use std::path::Path;

use tiger_ast::{lexer::Lexer, tiger::ExpParser};
use tiger_semant::check;

fn run_suite(name: &str, expected_count: usize) {
    let fixtures = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures");
    let root = fixtures.join("sml").join(name);
    let mut cases = fs::read_dir(root)
        .unwrap()
        .map(|entry| entry.unwrap().path())
        .filter(|path| path.extension().is_some_and(|ext| ext == "tig"))
        .collect::<Vec<_>>();
    cases.sort();
    assert_eq!(cases.len(), expected_count);
    let mut failures = vec![];
    for path in cases {
        let source = fs::read_to_string(&path).unwrap();
        let rust_expected = fixtures
            .join("rust")
            .join(name)
            .join(path.file_name().unwrap())
            .with_extension("errors");
        let expected_path = if rust_expected.is_file() {
            rust_expected
        } else {
            path.with_extension("errors")
        };
        let expected = match fs::read_to_string(expected_path) {
            Ok(text) => text,
            Err(error) if error.kind() == std::io::ErrorKind::NotFound => {
                String::new()
            }
            Err(error) => panic!("{}: {error}", path.display()),
        };
        let parsed = ExpParser::new().parse(Lexer::new(&source));
        if expected.contains(":error:syntax error:") {
            if parsed.is_ok() {
                failures
                    .push(format!("{}: expected syntax error", path.display()));
            }
            continue;
        }
        let program = match parsed {
            Ok(program) => program,
            Err(error) => {
                failures
                    .push(format!("{}: parse error {error}", path.display()));
                continue;
            }
        };
        let report = check(&program);
        let actual = report
            .diagnostics()
            .map(|diagnostic| diagnostic.render(&source))
            .collect::<Vec<_>>()
            .join("\n");
        if actual != expected.trim_end() {
            failures.push(format!(
                "{}\nexpected:\n{}\nactual:\n{}",
                path.display(),
                expected.trim_end(),
                actual
            ));
        }
    }
    assert!(failures.is_empty(), "\n{}", failures.join("\n\n"));
}

#[test]
fn own_programs_match_sml_diagnostics() {
    run_suite("programs", 45);
}

#[test]
fn semantic_programs_match_sml_diagnostics() {
    run_suite("semant", 30);
}
