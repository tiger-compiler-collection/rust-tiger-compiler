/// A point in the source: a byte offset counted from 0, not a line and column
/// and not a span. An infix operation, `:=` included, is placed on its
/// operator; anything else on where it starts, which is its keyword, its
/// leading name, or the first name of an lvalue.
pub type Pos = usize;
pub type Symbol = String;

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Expr {
    Nil,
    Int(i64),
    /// A string is a sequence of bytes: Tiger's `ord`, `chr` and `getchar`
    /// work a byte at a time, and no encoding is assumed of either the source
    /// or the value.
    Str(Vec<u8>, Pos),
    Call {
        function: Symbol,
        args: Vec<Expr>,
        pos: Pos,
    },
    Var(Var),
    Assign {
        var: Var,
        value: Box<Expr>,
        pos: Pos,
    },
    Record {
        type_id: Symbol,
        fields: Vec<Entry>,
        pos: Pos,
    },
    /// Each expression comes with where it starts in the source, which need
    /// not be its own position: in `(a + b; (c))` the `Op` is placed on `+`
    /// but its item starts at `a`, and `c` is placed on `c` but its item
    /// starts at the inner `(`.
    Seq(Vec<(Expr, Pos)>),
    Array {
        type_id: Symbol,
        size: Box<Expr>,
        init: Box<Expr>,
        pos: Pos,
    },
    /// Also the target of the parser's rewrites: `-e` is `0 - e`, placed on
    /// the minus sign.
    Op {
        left: Box<Expr>,
        oper: Opcode,
        right: Box<Expr>,
        pos: Pos,
    },
    /// Also the target of the parser's rewrites: `a & b` is
    /// `if a then b else 0`, and `a | b` is `if a then 1 else b`, placed on
    /// the operator.
    If {
        test: Box<Expr>,
        then_clause: Box<Expr>,
        else_clause: Option<Box<Expr>>,
        pos: Pos,
    },
    While {
        test: Box<Expr>,
        body: Box<Expr>,
        pos: Pos,
    },
    For {
        iter_id: Symbol,
        escape: bool,
        iter_init: Box<Expr>,
        iter_end: Box<Expr>,
        body: Box<Expr>,
        pos: Pos,
    },
    Break(Pos),
    Let {
        decs: Vec<Declaration>,
        body: Box<Expr>,
        pos: Pos,
    },
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Opcode {
    Mul,
    Div,
    Add,
    Sub,
    Eq,
    Neq,
    Gt,
    Lt,
    Ge,
    Le,
}

/// An lvalue. Every layer is placed on the first name of the whole lvalue, so
/// in `a.b[i]` the subscript, the field and `a` all start at `a`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Var {
    Simple(Symbol, Pos),
    Field(Box<Var>, Symbol, Pos),
    Subscript(Box<Var>, Box<Expr>, Pos),
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Ty {
    Name(Symbol, Pos),
    Record(Vec<Field>),
    /// Placed on the `array` keyword, not on the element type.
    Array(Symbol, Pos),
}

/// A function parameter or a field of a record type.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Field {
    pub name: Symbol,
    pub escape: bool,
    pub type_id: Symbol,
    pub pos: Pos,
}

/// A field initializer of a record expression, placed on the field name.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Entry {
    pub id: Symbol,
    pub value: Expr,
    pub pos: Pos,
}

/// A construct that ends with an expression, up to that expression (the
/// grammar's `Trailer`): the function that completes it with the
/// expression.
pub type Completion = Box<dyn FnOnce(Box<Expr>) -> Expr>;

/// The expression a parenthesized sequence or a `let` body stands for: a
/// single expression is itself, and none or several make a `Seq`. Nested
/// sequences are kept as they are.
pub fn make_seq(mut items: Vec<(Expr, Pos)>) -> Expr {
    if items.len() == 1 {
        items.pop().unwrap().0
    } else {
        Expr::Seq(items)
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Declaration {
    Var(VarDec),
    // vectors of function declarations and type declarations may contain
    // recursive or mutually recursive declartions.
    Function(Vec<FuncDec>),
    Type(Vec<TypeDec>),
}

/// Merges each run of adjacent function or type declarations into one group,
/// the unit of mutual recursion (Tiger manual, A.2). The parser yields every
/// declaration on its own, since the grammar has no way to tell where a run
/// of them ends and another begins.
pub fn group_declarations(decs: Vec<Declaration>) -> Vec<Declaration> {
    let mut groups: Vec<Declaration> = Vec::new();
    for dec in decs {
        let rest = match (groups.last_mut(), dec) {
            (Some(Declaration::Function(fs)), Declaration::Function(f)) => {
                fs.extend(f);
                None
            }
            (Some(Declaration::Type(ts)), Declaration::Type(t)) => {
                ts.extend(t);
                None
            }
            (_, dec) => Some(dec),
        };
        groups.extend(rest);
    }
    groups
}

// Every `escape` starts out `true`, as if each variable were used from a
// nested function and so had to live in memory; escape analysis is what
// clears it.

/// Placed on the `var` keyword; the type, if given, on its name.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct VarDec {
    pub name: Symbol,
    pub escape: bool,
    pub type_id: Option<(Symbol, Pos)>,
    pub init: Expr,
    pub pos: Pos,
}

/// Placed on the `function` keyword; the result type, if given, on its name.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FuncDec {
    pub name: Symbol,
    pub params: Vec<Field>,
    pub return_type: Option<(Symbol, Pos)>,
    pub body: Expr,
    pub pos: Pos,
}

/// Placed on the `type` keyword.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TypeDec {
    pub id: Symbol,
    pub value: Ty,
    pub pos: Pos,
}

#[cfg(test)]
mod tests {
    use super::*;

    fn var(name: &str) -> Declaration {
        Declaration::Var(VarDec {
            name: name.into(),
            escape: true,
            type_id: None,
            init: Expr::Nil,
            pos: 0,
        })
    }

    fn func(name: &str) -> FuncDec {
        FuncDec {
            name: name.into(),
            params: vec![],
            return_type: None,
            body: Expr::Nil,
            pos: 0,
        }
    }

    fn ty(id: &str) -> TypeDec {
        TypeDec {
            id: id.into(),
            value: Ty::Name("int".into(), 0),
            pos: 0,
        }
    }

    /// Declarations as the parser yields them: each in a group of its own.
    fn funcs(names: &[&str]) -> Vec<Declaration> {
        names
            .iter()
            .map(|name| Declaration::Function(vec![func(name)]))
            .collect()
    }

    fn tys(ids: &[&str]) -> Vec<Declaration> {
        ids.iter()
            .map(|id| Declaration::Type(vec![ty(id)]))
            .collect()
    }

    #[test]
    fn no_items_make_an_empty_sequence() {
        assert_eq!(make_seq(vec![]), Expr::Seq(vec![]));
    }

    #[test]
    fn one_item_is_the_expression_itself() {
        assert_eq!(make_seq(vec![(Expr::Break(3), 2)]), Expr::Break(3));
    }

    #[test]
    fn several_items_keep_their_order_and_positions() {
        let items = vec![(Expr::Int(1), 1), (Expr::Seq(vec![]), 4)];
        assert_eq!(make_seq(items.clone()), Expr::Seq(items));
    }

    #[test]
    fn no_declarations_make_no_groups() {
        assert_eq!(group_declarations(vec![]), vec![]);
    }

    #[test]
    fn adjacent_types_form_one_group_in_source_order() {
        assert_eq!(
            group_declarations(tys(&["a", "b", "c"])),
            vec![Declaration::Type(vec![ty("a"), ty("b"), ty("c")])]
        );
    }

    #[test]
    fn adjacent_functions_form_one_group_in_source_order() {
        assert_eq!(
            group_declarations(funcs(&["f", "g"])),
            vec![Declaration::Function(vec![func("f"), func("g")])]
        );
    }

    #[test]
    fn a_variable_ends_a_group() {
        let mut decs = funcs(&["f", "g"]);
        decs.push(var("x"));
        decs.extend(funcs(&["h"]));
        assert_eq!(
            group_declarations(decs),
            vec![
                Declaration::Function(vec![func("f"), func("g")]),
                var("x"),
                Declaration::Function(vec![func("h")]),
            ]
        );
    }

    #[test]
    fn a_declaration_of_the_other_kind_ends_a_group() {
        let mut decs = tys(&["a"]);
        decs.extend(funcs(&["f"]));
        decs.extend(tys(&["b"]));
        decs.extend(funcs(&["g", "h"]));
        assert_eq!(
            group_declarations(decs),
            vec![
                Declaration::Type(vec![ty("a")]),
                Declaration::Function(vec![func("f")]),
                Declaration::Type(vec![ty("b")]),
                Declaration::Function(vec![func("g"), func("h")]),
            ]
        );
    }

    #[test]
    fn variables_never_group() {
        assert_eq!(
            group_declarations(vec![var("x"), var("y")]),
            vec![var("x"), var("y")]
        );
    }
}
