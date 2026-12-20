// SPDX-License-Identifier: LicenseRef-MITNC-1.0

//! Lower and run each case of `testcases/cases.json`, and compare its output.

mod support;

use std::fs;
use std::panic;
use std::thread;

use tiger_testkit::cases;
use tiger_testkit::ir::End;

#[test]
fn testcases_print_their_expected_output() {
    let cases = cases::load();
    assert_eq!(cases.len(), 19);
    let mut failures = vec![];
    for case in &cases {
        let source = fs::read_to_string(&case.source).unwrap();
        let input = case.stdin.as_ref().map(|p| fs::read(p).unwrap());
        let input = input.unwrap_or_default();
        let expected = fs::read(&case.stdout).unwrap();
        // the interpreter recurses on calls
        let run = thread::Builder::new()
            .stack_size(1 << 28)
            .spawn(move || support::run(&source, &input))
            .unwrap()
            .join()
            .unwrap_or_else(|error| panic::resume_unwind(error));
        if (&run.end, &run.output) != (&End::Done, &expected) {
            let output = String::from_utf8_lossy(&run.output);
            failures.push(format!("{}: {:?}\n{output}", case.name, run.end));
        }
    }
    assert!(failures.is_empty(), "\n{}", failures.join("\n\n"));
}
