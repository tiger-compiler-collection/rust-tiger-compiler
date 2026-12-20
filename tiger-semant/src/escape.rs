// SPDX-License-Identifier: LicenseRef-MITNC-1.0

//! Escape analysis, Appel's `FindEscape` (section 6.2).

use tiger_ast::ast::{Declaration, Expr, FuncDec, Var};

use crate::env::ScopedEnv;

/// Set the `escape` flag of every variable, parameter, and loop variable in
/// `program`. One escapes when a function nested inside the one declaring it
/// uses it, and so must live in the frame; a use in an inner `let` or loop of
/// the same function does not count. Record fields keep their flags.
///
/// Like `FindEscape`, this runs on the parsed program, before or without
/// [`check`](crate::check), and ignores names it cannot resolve.
pub fn find_escapes(program: &mut Expr) {
    let mut finder = Finder {
        env: ScopedEnv::new(),
        depth: 0,
        escapes: vec![],
    };
    finder.expr(program);
}

/// Where a variable is declared: the function nesting depth, and the index of
/// its flag in `Finder::escapes`.
#[derive(Clone, Copy)]
struct Binding {
    depth: usize,
    slot: usize,
}

struct Finder {
    /// Only variables are bound. A function name hiding a variable cannot be
    /// read as one in a well-typed program, so functions are left out, as in
    /// the book.
    env: ScopedEnv<Binding>,
    /// The function nesting depth being traversed; the main program is 0.
    depth: usize,
    /// The flags of the variables bound in the open scopes, in binding order.
    /// The AST owns each flag, and gets it back when the scope ends.
    escapes: Vec<bool>,
}

impl Finder {
    /// Traverse in a new scope, returning the flags of the variables bound
    /// directly in it, in binding order.
    fn scope(&mut self, action: impl FnOnce(&mut Self)) -> Vec<bool> {
        let base = self.escapes.len();
        self.env.begin_scope();
        action(self);
        self.env.end_scope();
        self.escapes.split_off(base)
    }

    /// Declare a variable at the current depth, not escaping until a deeper
    /// function uses it.
    fn bind(&mut self, name: &str) {
        let slot = self.escapes.len();
        let binding = Binding {
            depth: self.depth,
            slot,
        };
        self.env.insert(name.into(), binding);
        self.escapes.push(false);
    }

    fn expr(&mut self, expr: &mut Expr) {
        match expr {
            Expr::Nil | Expr::Int(_) | Expr::Str(..) | Expr::Break(_) => {}
            Expr::Var(var) => self.var(var),
            Expr::Call { args, .. } => {
                args.iter_mut().for_each(|arg| self.expr(arg));
            }
            Expr::Assign { var, value, .. } => {
                self.var(var);
                self.expr(value);
            }
            Expr::Record { fields, .. } => {
                for field in fields {
                    self.expr(&mut field.value);
                }
            }
            Expr::Seq(items) => {
                items.iter_mut().for_each(|(expr, _)| self.expr(expr));
            }
            Expr::Array { size, init, .. } => {
                self.expr(size);
                self.expr(init);
            }
            Expr::Op { left, right, .. } => {
                self.expr(left);
                self.expr(right);
            }
            Expr::If {
                test,
                then_clause,
                else_clause,
                ..
            } => {
                self.expr(test);
                self.expr(then_clause);
                if let Some(expr) = else_clause {
                    self.expr(expr);
                }
            }
            Expr::While { test, body, .. } => {
                self.expr(test);
                self.expr(body);
            }
            Expr::For {
                iter_id,
                escape,
                iter_init,
                iter_end,
                body,
                ..
            } => {
                // The loop variable is only in scope in the body.
                self.expr(iter_init);
                self.expr(iter_end);
                let escapes = self.scope(|this| {
                    this.bind(iter_id);
                    this.expr(body);
                });
                *escape = escapes[0];
            }
            Expr::Let { decs, body, .. } => {
                // Each variable is in scope from its declaration to the end
                // of the body. Inner scopes take back their own flags, so the
                // ones left belong to these variables, in declaration order.
                let escapes = self.scope(|this| {
                    decs.iter_mut().for_each(|dec| this.declaration(dec));
                    this.expr(body);
                });
                let vars = decs.iter_mut().filter_map(|dec| match dec {
                    Declaration::Var(var) => Some(&mut var.escape),
                    _ => None,
                });
                for (escape, value) in vars.zip(escapes) {
                    *escape = value;
                }
            }
        }
    }

    fn var(&mut self, var: &mut Var) {
        match var {
            Var::Simple(name, _) => {
                if let Some(&Binding { depth, slot }) = self.env.get(name)
                    && depth < self.depth
                {
                    self.escapes[slot] = true;
                }
            }
            Var::Field(base, ..) => self.var(base),
            Var::Subscript(base, index, _) => {
                self.var(base);
                self.expr(index);
            }
        }
    }

    fn declaration(&mut self, dec: &mut Declaration) {
        match dec {
            Declaration::Var(var) => {
                // The initializer sees the previous binding of this name.
                self.expr(&mut var.init);
                self.bind(&var.name);
            }
            Declaration::Type(_) => {}
            Declaration::Function(decs) => {
                decs.iter_mut().for_each(|dec| self.function(dec));
            }
        }
    }

    fn function(&mut self, dec: &mut FuncDec) {
        self.depth += 1;
        let escapes = self.scope(|this| {
            for param in &dec.params {
                this.bind(&param.name);
            }
            this.expr(&mut dec.body);
        });
        self.depth -= 1;
        for (param, escape) in dec.params.iter_mut().zip(escapes) {
            param.escape = escape;
        }
    }
}
