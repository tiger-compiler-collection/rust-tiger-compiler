// SPDX-License-Identifier: LicenseRef-MITNC-1.0

//! Tests of the lexer and the parser together. Comments do not get to
//! the grammar, and string literals arrive with their escapes applied.

use lalrpop_util::ParseError;

use tiger_ast::ast::Expr;
use tiger_ast::lexer::LexicalError;
use tiger_ast::string_escapes::EscapeErrorKind;

mod common;
use common::parse;

fn string(input: &str, bytes: &[u8]) {
    // A string is placed on its opening quote, past any comment before it.
    let start = input.find('"').unwrap();
    assert_eq!(parse(input), Ok(Expr::Str(bytes.to_vec(), start)));
}

#[test]
fn comments_are_invisible_to_the_grammar() {
    for input in [
        r#""x""#,
        r#"/* a string */ "x""#,
        r#""x" /* a string */"#,
        r#"/* nested /* comments */ count as one */ "x""#,
    ] {
        string(input, b"x");
    }
    // A quote inside a comment is not where the string starts.
    assert_eq!(
        parse(r#"/*"not a string"*/ "x""#),
        Ok(Expr::Str(b"x".to_vec(), 19))
    );
}

#[test]
fn string_literals_arrive_decoded() {
    string(r#""plain""#, b"plain");
    string(
        r#""tab:\t nl:\n q:\" bs:\\ A:\065 nul:\^@""#,
        b"tab:\t nl:\n q:\" bs:\\ A:A nul:\0",
    );
    string("\"one\\\n    \\ line\"", b"one line");
    string(r#""\000\001\065\127""#, &[0x00, 0x01, 0x41, 0x7f]);
}

#[test]
fn a_string_is_never_read_as_code() {
    string(r#""/* not a comment */""#, b"/* not a comment */");
    string(r#""a \"quoted\" word""#, b"a \"quoted\" word");
}

#[test]
fn lexical_errors_surface_as_parse_errors() {
    assert_eq!(
        parse(r#""x" /* unterminated"#),
        Err(ParseError::User {
            error: LexicalError::UnterminatedComment { at: 4, depth: 1 }
        })
    );
    assert_eq!(
        parse(r#""unterminated"#),
        Err(ParseError::User {
            error: LexicalError::UnterminatedString { at: 0 }
        })
    );
    assert_eq!(
        parse(r#""bad \escape""#),
        Err(ParseError::User {
            error: LexicalError::BadStringEscape {
                at: 5,
                kind: EscapeErrorKind::UnknownEscape('e')
            }
        })
    );
}

#[test]
fn syntax_errors_report_a_token_and_a_span() {
    let error = parse(r#""one" /* hole */ "two""#)
        .expect_err("an expression is one string");
    match error {
        ParseError::UnrecognizedToken {
            token: (start, token, end),
            ..
        } => {
            // The span points past the comment, at the second literal.
            assert_eq!((start, end), (17, 22));
            assert_eq!(token.to_string(), r#""two""#);
        }
        other => panic!("expected an unrecognized token, got {other:?}"),
    }
}
