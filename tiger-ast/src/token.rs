// SPDX-License-Identifier: LicenseRef-MITNC-1.0

//! The tokens of Tiger: the output of the [lexer](crate::lexer), and the
//! terminals of `tiger.lalrpop`. Each variant has its Logos rule.

use std::fmt;

use logos::Logos;

use crate::lexer::{LexicalError, skip_comment, string};
use crate::string_escapes::Literal;

/// A Tiger token. An identifier borrows its name from the source; a literal
/// owns the bytes that its escapes make. Whitespace is ASCII only, so that a
/// Unicode blank is an unexpected character.
#[derive(Logos, Debug, Clone, PartialEq, Eq)]
#[logos(error(LexicalError, LexicalError::unexpected))]
#[logos(skip r"[ \t\n\r\x0C]+")]
#[logos(skip(r"/\*", skip_comment))]
pub enum Token<'input> {
    #[token("\"", string)]
    Str(Vec<u8>),
    #[regex("[A-Za-z][A-Za-z0-9_]*")]
    ID(&'input str),
    #[regex("[0-9]+", |lex| lex.slice().parse::<i64>().map_err(|_| {
        LexicalError::IntegerOverflow { at: lex.span().start }
    }))]
    Int(i64),
    #[token("*")]
    Mul,
    #[token("/")]
    Divide,
    #[token("+")]
    Plus,
    #[token("-")]
    Minus,
    #[token("<")]
    Lt,
    #[token("=")]
    Eq,
    #[token(">")]
    Gt,
    #[token("<=")]
    Le,
    #[token(">=")]
    Ge,
    #[token("<>")]
    Neq,
    #[token("&")]
    And,
    #[token("|")]
    Or,
    #[token("let")]
    Let,
    #[token("in")]
    In,
    #[token("end")]
    End,
    #[token("function")]
    Function,
    #[token("var")]
    Var,
    #[token(":=")]
    Assign,
    #[token("nil")]
    Nil,
    #[token("if")]
    If,
    #[token("else")]
    Else,
    #[token("then")]
    Then,
    #[token("while")]
    While,
    #[token("do")]
    Do,
    #[token("for")]
    For,
    #[token("to")]
    To,
    #[token("break")]
    Break,
    #[token("array")]
    Array,
    #[token("type")]
    Type,
    #[token("of")]
    Of,
    #[token("[")]
    LBracket,
    #[token("]")]
    RBracket,
    #[token("(")]
    LParen,
    #[token(")")]
    RParen,
    #[token("{")]
    LBrace,
    #[token("}")]
    RBrace,
    #[token(",")]
    Comma,
    #[token(".")]
    Dot,
    #[token(":")]
    Colon,
    #[token(";")]
    Semicolon,
}

impl fmt::Display for Token<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Token::Str(bytes) => write!(f, "{}", Literal(bytes)),
            Token::ID(name) => write!(f, "{}", name),
            Token::Int(integers) => write!(f, "{}", integers),
            Token::Plus => f.write_str("+"),
            Token::Minus => f.write_str("-"),
            Token::Mul => f.write_str("*"),
            Token::Divide => f.write_str("/"),
            Token::Lt => f.write_str("<"),
            Token::Eq => f.write_str("="),
            Token::Gt => f.write_str(">"),
            Token::Le => f.write_str("<="),
            Token::Ge => f.write_str(">="),
            Token::Neq => f.write_str("<>"),
            Token::Let => f.write_str("let"),
            Token::In => f.write_str("in"),
            Token::End => f.write_str("end"),
            Token::Function => f.write_str("function"),
            Token::Var => f.write_str("var"),
            Token::Assign => f.write_str(":="),
            Token::Nil => f.write_str("nil"),
            Token::If => f.write_str("if"),
            Token::Else => f.write_str("else"),
            Token::Then => f.write_str("then"),
            Token::While => f.write_str("while"),
            Token::Do => f.write_str("do"),
            Token::For => f.write_str("for"),
            Token::To => f.write_str("to"),
            Token::Break => f.write_str("break"),
            Token::Array => f.write_str("array"),
            Token::Type => f.write_str("type"),
            Token::Of => f.write_str("of"),
            Token::And => f.write_str("&"),
            Token::Or => f.write_str("|"),
            Token::LBracket => f.write_str("["),
            Token::RBracket => f.write_str("]"),
            Token::LParen => f.write_str("("),
            Token::RParen => f.write_str(")"),
            Token::LBrace => f.write_str("{"),
            Token::RBrace => f.write_str("}"),
            Token::Comma => f.write_str(","),
            Token::Dot => f.write_str("."),
            Token::Colon => f.write_str(":"),
            Token::Semicolon => f.write_str(";"),
        }
    }
}
