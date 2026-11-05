//! Lower and run each case of `testcases/cases.json`, and compare its output.

mod support;

use std::collections::HashMap;
use std::fs;
use std::panic;
use std::path::Path;
use std::thread;

use tiger_testkit::ir::End;

/// The cases, objects of string fields as `cases.json` writes them: no
/// field holds a brace, a comma or a colon.
fn cases(json: &str) -> Vec<HashMap<String, String>> {
    json.split('{')
        .skip(1)
        .map(|object| {
            let object = &object[..object.find('}').unwrap()];
            object
                .split(',')
                .filter_map(|field| field.split_once(':'))
                .map(|(key, value)| (unquote(key), unquote(value)))
                .collect()
        })
        .collect()
}

fn unquote(s: &str) -> String {
    s.trim().trim_matches('"').to_owned()
}

#[test]
fn testcases_print_their_expected_output() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../testcases");
    let cases = cases(&fs::read_to_string(root.join("cases.json")).unwrap());
    assert_eq!(cases.len(), 19);
    let mut failures = vec![];
    for case in &cases {
        let read = |key: &str| case.get(key).map(|p| fs::read(root.join(p)));
        let source = read("source").unwrap().unwrap();
        let source = String::from_utf8(source).unwrap();
        let input = read("stdin").transpose().unwrap().unwrap_or_default();
        let expected = read("stdout").unwrap().unwrap();
        // the interpreter recurses on calls
        let run = thread::Builder::new()
            .stack_size(1 << 28)
            .spawn(move || support::run(&source, &input))
            .unwrap()
            .join()
            .unwrap_or_else(|error| panic::resume_unwind(error));
        if (&run.end, &run.output) != (&End::Done, &expected) {
            let output = String::from_utf8_lossy(&run.output);
            failures.push(format!("{}: {:?}\n{output}", case["name"], run.end));
        }
    }
    assert!(failures.is_empty(), "\n{}", failures.join("\n\n"));
}
