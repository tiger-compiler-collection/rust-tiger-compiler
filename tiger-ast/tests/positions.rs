// SPDX-License-Identifier: LicenseRef-MITNC-1.0

//! Tests of positions. A position is a byte offset into the source, from 0.
//! All the bytes before a token count, also those of whitespace and comments.

mod common;
use common::{name, op, parse, read};
use tiger_ast::ast::Opcode;

#[test]
fn whitespace_line_breaks_and_comments_count_toward_offsets() {
    assert_eq!(
        parse("/* note */\n\ta\r\n  + b"),
        Ok(op(
            read(name("a", 12)),
            Opcode::Add,
            read(name("b", 19)),
            17
        ))
    );
}

#[test]
fn offsets_count_bytes_not_characters() {
    // `é`, `→` and `🐯` take 2, 3 and 4 bytes in UTF-8, so `x` comes after 12
    // characters but 18 bytes.
    let input = "/* é → 🐯 */ x";
    assert_eq!(input.chars().position(|c| c == 'x'), Some(12));
    assert_eq!(parse(input), Ok(read(name("x", 18))));
}
