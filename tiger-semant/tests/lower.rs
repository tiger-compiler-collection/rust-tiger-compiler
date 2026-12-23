// SPDX-License-Identifier: LicenseRef-MITNC-1.0

//! Tests of lowering. Each program must pass the IR checkers and run as
//! expected on the interpreter.

mod support;

use std::fs;
use std::path::Path;

use support::lowered;
use tiger_opt::sem::Fault;
use tiger_opt::shape::{Shape, Ty};
use tiger_testkit::ir::End;

/// Run `source` on `input`; it must end as `end`, with output `output`.
fn expect_run(source: &str, input: &str, output: &str, end: End) {
    let run = support::run(source, input.as_bytes());
    let actual = String::from_utf8_lossy(&run.output);
    assert_eq!((actual.as_ref(), run.end), (output, end), "{source}");
}

/// Run `source` without input; it must finish with output `output`.
fn expect(source: &str, output: &str) {
    expect_run(source, "", output, End::Done);
}

fn expect_fault(source: &str, output: &str, fault: Fault) {
    expect_run(source, "", output, End::Fault(fault));
}

// ----- values and operators ---------------------------------------------

#[test]
fn strings_are_printed() {
    expect(r#"print("hello\n")"#, "hello\n");
    expect(r#"(print("a"); print(""); print("a"))"#, "aa");
}

#[test]
fn integer_arithmetic() {
    expect(
        r#"print(chr(ord("0") + (7 - 2) * 3 / 4 + 10 / 5 + 1))"#,
        "6",
    );
    // division truncates towards zero
    expect(r#"print(chr(ord("0") - -7 / 2))"#, "3");
    expect_fault(r#"print(chr(1 / 0))"#, "", Fault::DivByZero);
}

#[test]
fn integer_comparisons() {
    expect(
        r#"
        let var s := ""
        in s := concat(s, if 1 < 2 then "t" else "f");
           s := concat(s, if 2 <= 2 then "t" else "f");
           s := concat(s, if 3 > 2 then "t" else "f");
           s := concat(s, if 2 > 2 then "t" else "f");
           s := concat(s, if 2 >= 3 then "t" else "f");
           s := concat(s, if 2 = 2 then "t" else "f");
           s := concat(s, if 2 <> 2 then "t" else "f");
           s := concat(s, if 1 & 0 then "t" else "f");
           s := concat(s, if 0 | 2 then "t" else "f");
           print(s)
        end"#,
        "tttfftfft",
    );
}

#[test]
fn strings_compare_by_their_characters() {
    expect(
        r#"
        let var s := ""
        in s := concat(s, if "a" < "b" then "t" else "f");
           s := concat(s, if "ab" < "a" then "t" else "f");
           s := concat(s, if "" <= "" then "t" else "f");
           s := concat(s, if "b" > "ab" then "t" else "f");
           s := concat(s, if "a" >= "b" then "t" else "f");
           s := concat(s, if "ab" = concat("a", "b") then "t" else "f");
           s := concat(s, if "ab" <> concat("a", "b") then "t" else "f");
           print(s)
        end"#,
        "tfttftf",
    );
}

#[test]
fn library_functions() {
    expect(r#"print(substring("hello", 1, 3))"#, "ell");
    expect(r#"print(chr(ord("0") + size("hello")))"#, "5");
    expect(r#"print(chr(ord("0") + not(0) + not(7)))"#, "1");
    expect(r#"print(chr(ord("0") + 1 + ord("")))"#, "0");
    expect_fault(r#"print(substring("ab", 1, 2))"#, "", Fault::SubstringRange);
    expect_fault(r#"(print("a"); chr(256))"#, "a", Fault::ChrRange);
    expect_run(
        r#"(print("a"); exit(3); print("b"))"#,
        "",
        "a",
        End::Exit(3),
    );
    expect_run(
        r#"print(concat(getchar(), concat(getchar(), getchar())))"#,
        "xy",
        "xy",
        End::Done,
    );
}

// ----- records and arrays -----------------------------------------------

#[test]
fn records() {
    expect(
        r#"
        let type p = {x: int, y: string}
            var r := p{x = 1, y = "a"}
            var q := p{x = 1, y = "a"}
        in r.x := r.x + 1;
           print(r.y);
           print(chr(ord("0") + r.x));
           if r = q then print("same") else print("other");
           q := r;
           if r = q then print("same") else print("other")
        end"#,
        "a2othersame",
    );
}

#[test]
fn nil_records() {
    expect(
        r#"
        let type l = {h: int, t: l}
            var a : l := nil
            var b := l{h = 1, t = nil}
        in if a = nil then print("nil");
           if b <> nil then print("node");
           if b.t = a then print("end");
           b.t := l{h = 2, t = nil};
           print(chr(ord("0") + b.t.h))
        end"#,
        "nilnodeend2",
    );
    // the unused value of the last expression is still evaluated
    expect_fault(
        r#"
        let type l = {h: int}
            var a : l := nil
        in print("a"); a.h
        end"#,
        "a",
        Fault::Nil,
    );
}

#[test]
fn arrays() {
    expect(
        r#"
        let type a = array of int
            var v := a[5] of 1
            var s := 0
        in for i := 0 to 4 do v[i] := v[i] * i;
           for i := 0 to 4 do s := s + v[i];
           print(chr(ord("0") + s))
        end"#,
        ":",
    );
    expect(
        r#"
        let type r = {x: int}
            type ra = array of r
            var a := ra[3] of nil
        in a[1] := r{x = 4};
           if a[0] = nil then print(chr(ord("0") + a[1].x))
        end"#,
        "4",
    );
    expect_fault(
        r#"let type a = array of int var v := a[2] of 0 in v[2] end"#,
        "",
        Fault::Bounds,
    );
    expect_fault(
        r#"let type a = array of int var v := a[2] of 0 in v[-1] := 1 end"#,
        "",
        Fault::Bounds,
    );
    expect_fault(
        r#"let type a = array of string var v := a[-1] of "" in () end"#,
        "",
        Fault::NegativeSize,
    );
}

/// The place of an assignment is found and checked before the statements
/// of its value run.
#[test]
fn assignment_checks_its_place_first() {
    expect_fault(
        r#"
        let type a = array of int
            var v := a[2] of 0
        in v[5] := (print("x"); 1)
        end"#,
        "",
        Fault::Bounds,
    );
    expect_fault(
        r#"
        let type r = {f: int}
            var x : r := nil
        in x.f := (print("x"); 1)
        end"#,
        "",
        Fault::Nil,
    );
    expect(
        r#"
        let type a = array of string
            var v := a[2] of "-"
            var i := 0
        in v[i] := (i := 1; print("x"); "y");
           print(v[0]); print(v[1])
        end"#,
        "xy-",
    );
}

// ----- evaluation order -------------------------------------------------

#[test]
fn operands_run_left_to_right() {
    expect(
        r#"print(chr(ord("0") + (print("a"); 1) + (print("b"); 2)))"#,
        "ab3",
    );
    // the left operand is read before the right one changes it
    expect(
        r#"
        let var x := 1
        in print(chr(ord("0") + x + (x := 5; x)))
        end"#,
        "6",
    );
    expect(
        r#"
        let var s := "ab"
        in print(concat(s, (s := "cd"; s)))
        end"#,
        "abcd",
    );
    // a fault on the left comes before the statements on the right
    expect_fault(
        r#"
        let var z := 0
        in print(chr(1 / z + (print("x"); 1)))
        end"#,
        "",
        Fault::DivByZero,
    );
    expect_fault(r#"(1 / 0; print("x"))"#, "", Fault::DivByZero);
}

// ----- control flow -----------------------------------------------------

#[test]
fn conditionals_with_values() {
    expect(
        r#"
        let type r = {a: int}
            var x : r := if 1 then nil else nil
            var y : r := if 0 then nil else r{a = 3}
            var s := if 2 > 1 then "t" else "f"
        in if x = nil then print("nil");
           print(chr(ord("0") + y.a));
           print(s)
        end"#,
        "nil3t",
    );
}

#[test]
fn loops_and_break() {
    expect(
        r#"
        let var s := 0
        in for i := 1 to 10 do s := s + i;
           print(chr(ord("0") + s / 10));
           print(chr(ord("0") + s - s / 10 * 10))
        end"#,
        "55",
    );
    expect(
        r#"
        let var i := 0
        in while 1 do (i := i + 1; if i = 3 then break; print("a"));
           for j := 1 to 9 do (if j = 3 then break; print("b"));
           for j := 2 to 1 do print("never");
           while 0 do print("never")
        end"#,
        "aabb",
    );
    expect(
        r#"
        for i := 1 to 3 do
            for j := 1 to 3 do
                (if j > i then break; print(chr(ord("0") + j)))"#,
        "112123",
    );
}

/// A `for` loop compares before it increments, so it ends at the largest
/// integer.
#[test]
fn for_loops_end_at_the_largest_integer() {
    expect(
        r#"
        let var n := 0
        in for i := 9223372036854775806 to 9223372036854775807 do
               n := n + 1;
           print(chr(ord("0") + n))
        end"#,
        "2",
    );
}

/// A `break` in the test of a `while` leaves the enclosing loop.
#[test]
fn break_in_a_while_test_leaves_the_enclosing_loop() {
    expect(
        r#"
        let var i := 0
            var n := 0
        in while 1 do
               (while (i := i + 1; if i > 5 then break; i < 100) do
                    n := n + 1;
                print("never"));
           print(chr(ord("0") + n))
        end"#,
        "5",
    );
}

/// Code after a `break` is dropped, even inside an expression.
#[test]
fn break_inside_expressions() {
    expect(
        r#"
        (while 1 do print(concat("a", (break; "b")));
         while 1 do let var x := break in print("no"); (x + 1; ()) end;
         for i := 1 to 3 do (print("a"); if i = 2 then break);
         while 1 do print(chr(1 + (if 1 then break else break)));
         print("ok"))"#,
        "aaok",
    );
}

#[test]
fn unit_variables_have_no_storage() {
    expect(
        r#"let var u := () var v := print("a") in u; v; print("b") end"#,
        "ab",
    );
}

// ----- functions ---------------------------------------------------------

#[test]
fn functions_and_recursion() {
    expect(
        r#"
        let function fact(n: int): int =
                if n = 0 then 1 else n * fact(n - 1)
            function greet(s: string): string = concat("hi ", s)
        in print(chr(ord("0") + fact(3)));
           print(greet("you"))
        end"#,
        "6hi you",
    );
    expect(
        r#"
        let function even(n: int): int = if n = 0 then 1 else odd(n - 1)
            function odd(n: int): int = if n = 0 then 0 else even(n - 1)
        in print(if even(10) then "even" else "odd");
           print(if odd(7) then "odd" else "even")
        end"#,
        "evenodd",
    );
}

#[test]
fn records_through_functions() {
    expect(
        r#"
        let type node = {v: int, next: node}
            function cons(v: int, next: node): node =
                node{v = v, next = next}
            function sum(l: node): int =
                if l = nil then 0 else l.v + sum(l.next)
            function last(l: node): node =
                if l = nil then nil
                else if l.next = nil then l else last(l.next)
            var l := last(cons(4, cons(5, nil)))
        in print(chr(ord("0") + sum(cons(1, cons(2, cons(3, nil))))));
           print(chr(ord("0") + l.v));
           if last(nil) = nil then print("nil")
        end"#,
        "65nil",
    );
}

/// An escaping variable lives in the frame record of its function, which
/// nested functions reach through static links.
#[test]
fn nested_functions_share_variables() {
    expect(
        r#"
        let var n := 0
            function inc() = n := n + 1
        in inc(); inc();
           print(chr(ord("0") + n))
        end"#,
        "2",
    );
    // two levels out, read and written
    expect(
        r#"
        let function f(x: int): int =
                let function g(): int =
                        let function h(): int = (x := x + 1; x)
                        in h() + x end
                in g() + x end
        in print(chr(ord("0") + f(1)))
        end"#,
        "6",
    );
    // an escaping parameter
    expect(
        r#"
        let function count(n: int): int =
                let function down() = if n > 0 then (n := n - 1; down())
                in down(); n end
        in print(chr(ord("0") + count(5)))
        end"#,
        "0",
    );
    // an escaping loop variable
    expect(
        r#"
        let var s := ""
        in for i := 1 to 3 do
               let function digit(): string = chr(ord("0") + i)
               in s := concat(s, digit()) end;
           print(s)
        end"#,
        "123",
    );
}

/// Each call has a frame record of its own.
#[test]
fn each_activation_has_its_own_frame() {
    expect(
        r#"
        let function f(n: int): int =
                let function get(): int = n
                in if n = 0 then 0 else get() + f(n - 1) end
        in print(chr(ord("0") + f(3)))
        end"#,
        "6",
    );
}

/// A call of a function declared further out passes the frame record of
/// the function it was declared in, found along the static links.
#[test]
fn calls_pass_static_links() {
    expect(
        r#"
        let var count := 0
            function tick() = count := count + 1
            function f(n: int) =
                let function g(k: int) = (tick(); if k > 0 then g(k - 1))
                in g(n) end
        in f(3);
           print(chr(ord("0") + count))
        end"#,
        "4",
    );
}

/// Variables declared after the frame record is made hold placeholders
/// until then: `nil` for a record, a pointer never assigned for a string
/// or an array.
#[test]
fn escaping_variables_of_every_type() {
    expect(
        r#"
        let type r = {a: int}
            type arr = array of int
            function one(): int = 1
            var s := "s"
            var x := r{a = one()}
            var v := arr[1] of 2
            function show(): string =
                concat(s, chr(ord("0") + x.a + v[0]))
        in print(show());
           s := "t"; x.a := 4; v[0] := 5;
           print(show())
        end"#,
        "s3t9",
    );
}

/// Only escaping variables go in frame records: here `y`, not `x` or the
/// parameter `n`, so main's record has one field and `f` makes none.  (The
/// parser marks every variable as escaping until `find_escapes` runs.)
#[test]
fn only_escaping_variables_go_in_frames() {
    let lowered = lowered(
        r#"
        let var x := 1
            var y := 2
            function f(n: int): int = y + n
        in x + f(3)
        end"#,
    );
    let shapes = &lowered.cert.shapes;
    let [Shape::Record(main_frame)] = &shapes[..] else {
        panic!("one shape, main's frame record: {shapes:?}");
    };
    assert!(matches!(main_frame[..], [Ty::Int]), "{shapes:?}");
}

// ----- checked programs -------------------------------------------------

/// Every program of the SML fixtures that checks lowers to IR that passes
/// both checkers.
#[test]
fn checked_fixtures_lower() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures");
    let mut count = 0;
    for suite in ["programs", "semant"] {
        for entry in fs::read_dir(root.join("sml").join(suite)).unwrap() {
            let path = entry.unwrap().path();
            if path.extension().is_none_or(|ext| ext != "tig") {
                continue;
            }
            let errors = path.with_extension("errors");
            let source = fs::read_to_string(&path).unwrap();
            if errors.is_file() {
                continue;
            }
            lowered(&source);
            count += 1;
        }
    }
    assert_eq!(count, 20);
}

/// The two larger programs of the fixtures print what they compute.
#[test]
fn fixture_programs_run() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("tests/fixtures/sml/programs");
    let read = |name: &str| fs::read_to_string(root.join(name)).unwrap();
    expect(&read("merge_lists.tig"), "1 2 3 4 5 6 7 \n");
    expect(&read("permutations.tig"), "abc\nacb\nbac\nbca\ncab\ncba\n");
}
