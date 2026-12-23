// SPDX-License-Identifier: LicenseRef-MITNC-1.0

use lalrpop_util::{ParseError, lalrpop_mod};

pub mod ast;
pub mod lexer;
pub mod string_escapes;
pub mod token;

lalrpop_mod!(
    #[rustfmt::skip]
    pub tiger
);

/// A syntax error: the byte it is at, and what it is.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SyntaxError {
    pub pos: ast::Pos,
    pub message: String,
}

/// Parse a whole program.
pub fn parse(source: &str) -> Result<ast::Expr, SyntaxError> {
    let parsed = tiger::ExpParser::new().parse(lexer::Lexer::new(source));
    parsed.map_err(|e| {
        let (pos, message) = match e {
            ParseError::InvalidToken { location } => {
                (location, "invalid token".to_owned())
            }
            ParseError::UnrecognizedEof { location, .. } => {
                (location, "unexpected end of input".to_owned())
            }
            ParseError::UnrecognizedToken {
                token: (at, t, _), ..
            } => (at, format!("unexpected `{t}`")),
            ParseError::ExtraToken { token: (at, t, _) } => {
                (at, format!("`{t}` after the end of the program"))
            }
            ParseError::User { error } => (error.at(), error.fault()),
        };
        SyntaxError { pos, message }
    })
}
