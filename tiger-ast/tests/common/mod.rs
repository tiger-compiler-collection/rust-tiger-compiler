// SPDX-License-Identifier: LicenseRef-MITNC-1.0

#![allow(dead_code)]

use lalrpop_util::ParseError;
use tiger_ast::ast::{Expr, Opcode, Pos, Var};
use tiger_ast::lexer::{Lexer, LexicalError};
use tiger_ast::token::Token;

pub fn parse(
    input: &str,
) -> Result<Expr, ParseError<usize, Token<'_>, LexicalError>> {
    tiger_ast::tiger::ExpParser::new().parse(Lexer::new(input))
}

pub fn int(value: i64) -> Expr {
    Expr::Int(value)
}

pub fn op(left: Expr, oper: Opcode, right: Expr, pos: Pos) -> Expr {
    Expr::Op {
        left: Box::new(left),
        oper,
        right: Box::new(right),
        pos,
    }
}

/// `-e`, as the parser rewrites it: `0 - e`, placed on the minus sign.
pub fn neg(e: Expr, minus: Pos) -> Expr {
    op(int(0), Opcode::Sub, e, minus)
}

/// `a & b`, as the parser rewrites it: `if a then b else 0`, placed on the
/// operator.
pub fn and(a: Expr, b: Expr, amp: Pos) -> Expr {
    if_expr(a, b, Some(int(0)), amp)
}

/// `a | b`, as the parser rewrites it: `if a then 1 else b`, placed on the
/// operator.
pub fn or(a: Expr, b: Expr, bar: Pos) -> Expr {
    if_expr(a, int(1), Some(b), bar)
}

pub fn name(id: &str, pos: Pos) -> Var {
    Var::Simple(id.into(), pos)
}

pub fn field(base: Var, id: &str, pos: Pos) -> Var {
    Var::Field(Box::new(base), id.into(), pos)
}

pub fn subscript(base: Var, index: Expr, pos: Pos) -> Var {
    Var::Subscript(Box::new(base), Box::new(index), pos)
}

pub fn read(value: Var) -> Expr {
    Expr::Var(value)
}

pub fn assign(target: Var, value: Expr, pos: Pos) -> Expr {
    Expr::Assign {
        var: target,
        value: Box::new(value),
        pos,
    }
}

pub fn call(function: &str, args: Vec<Expr>, pos: Pos) -> Expr {
    Expr::Call {
        function: function.into(),
        args,
        pos,
    }
}

/// A sequence, each expression paired with where it starts in the source.
pub fn seq(items: Vec<(Expr, Pos)>) -> Expr {
    Expr::Seq(items)
}

pub fn if_expr(
    test: Expr,
    then_clause: Expr,
    else_clause: Option<Expr>,
    pos: Pos,
) -> Expr {
    Expr::If {
        test: Box::new(test),
        then_clause: Box::new(then_clause),
        else_clause: else_clause.map(Box::new),
        pos,
    }
}
