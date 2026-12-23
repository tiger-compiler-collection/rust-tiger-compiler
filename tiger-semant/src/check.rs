// SPDX-License-Identifier: LicenseRef-MITNC-1.0

use std::collections::HashSet;

use tiger_ast::ast::{
    Declaration, Expr, Field, FuncDec, Opcode, Pos, Symbol, Ty, TypeDec, Var,
    VarDec,
};
use tiger_opt::ir::Prog;
use tiger_opt::shape::{self, Cert};

use crate::diagnostic::{Diagnostic, DiagnosticKind as Kind, DuplicateKind};
use crate::env::{ScopedEnv, ValueEntry, base_types, base_values};
use crate::escape::find_escapes;
use crate::translate::{Access, Frag, Operands, Place, Translate};
use crate::types::{Type, TypeId, TypeStore};

type Result<T> = std::result::Result<T, Diagnostic>;

/// The result and all diagnostic type IDs belong to `types`, even on failure.
/// Warnings precede the first error; checking stops at that error.
#[derive(Debug)]
pub struct CheckReport {
    pub types: TypeStore,
    pub result: Result<TypeId>,
    pub warnings: Vec<Diagnostic>,
}

impl CheckReport {
    pub fn diagnostics(&self) -> impl Iterator<Item = &Diagnostic> {
        self.warnings.iter().chain(self.result.as_ref().err())
    }
}

/// Check a parsed program. It does not print or change the AST, and it does
/// not keep the IR.
///
/// ```
/// use tiger_ast::{lexer::Lexer, tiger::ExpParser};
/// use tiger_semant::{check, types::TypeId};
///
/// let program = ExpParser::new().parse(Lexer::new("1 + 2")).unwrap();
/// let report = check(&program);
/// assert_eq!(report.result, Ok(TypeId::INT));
/// assert!(report.warnings.is_empty());
/// ```
pub fn check(program: &Expr) -> CheckReport {
    run(program).0
}

/// A program in the IR of `tiger-opt`, and its certificate.
#[derive(Debug)]
pub struct Lowered {
    pub prog: Prog,
    pub cert: Cert,
}

/// Check `program` and lower it to the IR, after setting its escape flags
/// ([`find_escapes`]), which decide what goes in frame records. The IR
/// comes when the check succeeds.
pub fn lower(program: &mut Expr) -> (CheckReport, Option<Lowered>) {
    find_escapes(program);
    let (report, tr, body) = run(program);
    let lowered = body.map(|body| {
        let (prog, cert) = tr.finish(body);
        Lowered { prog, cert }
    });
    (report, lowered)
}

/// The report, and the IR of the main expression if the check succeeds.
fn run(program: &Expr) -> (CheckReport, Translate, Option<Frag>) {
    let mut checker = Checker {
        types: TypeStore::new(),
        tenv: base_types(),
        venv: base_values(),
        in_loop: false,
        loops: 0,
        warnings: vec![],
        tr: Translate::new(),
    };
    let (result, body) = match checker.expr(program) {
        Ok(ExpTy { ty, frag }) => (Ok(ty), Some(frag)),
        Err(error) => (Err(error), None),
    };
    let report = CheckReport {
        types: checker.types,
        result,
        warnings: checker.warnings,
    };
    (report, checker.tr, body)
}

/// A checked expression: its type and its IR, like SML's `expty`.
struct ExpTy {
    ty: TypeId,
    frag: Frag,
}

impl ExpTy {
    fn ok(ty: TypeId, frag: Frag) -> Result<Self> {
        Ok(ExpTy { ty, frag })
    }
}

struct Checker {
    types: TypeStore,
    tenv: ScopedEnv<TypeId>,
    venv: ScopedEnv<ValueEntry>,
    /// Whether `break` exits a loop of the function being checked.
    in_loop: bool,
    /// The IR loops that lowering has put between a `break` here and the
    /// IR loop of its Tiger loop: the `n` of its `Break(n)`.
    loops: u32,
    warnings: Vec<Diagnostic>,
    tr: Translate,
}

impl Checker {
    /// Restore scopes on both success and an early Result return.
    fn with_scope<T>(
        &mut self,
        action: impl FnOnce(&mut Self) -> Result<T>,
    ) -> Result<T> {
        self.tenv.begin_scope();
        self.venv.begin_scope();
        let result = action(self);
        self.venv.end_scope();
        self.tenv.end_scope();
        result
    }

    /// Check a loop body or a function body, like SML's
    /// `transExp (venv, tenv, in_loop) body`.
    fn body(&mut self, body: &Expr, in_loop: bool) -> Result<ExpTy> {
        let outer = (self.in_loop, self.loops);
        (self.in_loop, self.loops) = (in_loop, 0);
        let result = self.expr(body);
        (self.in_loop, self.loops) = outer;
        result
    }

    /// The certificate's type of a value of type `id`, which has one.
    fn value_ty(&mut self, id: TypeId) -> shape::Ty {
        let ty = self.tr.ty(&self.types, id);
        ty.expect("a checked value is an integer, a string, or a reference")
    }

    fn expect(&self, actual: TypeId, expected: TypeId, pos: Pos) -> Result<()> {
        ensure(self.types.is_assignable(actual, expected), || {
            Kind::TypeMismatch { expected, actual }.at(pos)
        })
    }

    /// SML's `checkType (trexp expr, expected, pos)`.
    fn check_expr(
        &mut self,
        expr: &Expr,
        ty: TypeId,
        pos: Pos,
    ) -> Result<Frag> {
        let actual = self.expr(expr)?;
        self.expect(actual.ty, ty, pos)?;
        Ok(actual.frag)
    }

    // Each lookup takes the diagnostic for its context, as a variant
    // constructor such as `Kind::UndefinedRecord`.

    fn lookup_type(
        &self,
        name: &str,
        pos: Pos,
        undefined: fn(Symbol) -> Kind,
    ) -> Result<TypeId> {
        let ty = self.tenv.get(name).copied();
        ty.ok_or_else(|| undefined(name.into()).at(pos))
    }

    fn lookup_value(
        &self,
        name: &str,
        pos: Pos,
        undefined: fn(Symbol) -> Kind,
    ) -> Result<&ValueEntry> {
        let value = self.venv.get(name);
        value.ok_or_else(|| undefined(name.into()).at(pos))
    }

    fn record_fields(
        &self,
        ty: TypeId,
        pos: Pos,
        not_record: fn(TypeId) -> Kind,
    ) -> Result<&[(Symbol, TypeId)]> {
        match self.types.get(self.types.actual(ty)) {
            Type::Record(fields) => Ok(fields),
            _ => Err(not_record(ty).at(pos)),
        }
    }

    fn array_element(
        &self,
        ty: TypeId,
        pos: Pos,
        not_array: fn(TypeId) -> Kind,
    ) -> Result<TypeId> {
        match self.types.get(self.types.actual(ty)) {
            Type::Array(element) => Ok(*element),
            _ => Err(not_array(ty).at(pos)),
        }
    }

    /// The declared types of record fields or function parameters, in order.
    fn field_types(&self, fields: &[Field]) -> Result<Vec<TypeId>> {
        fields
            .iter()
            .map(|f| self.lookup_type(&f.type_id, f.pos, Kind::UndefinedType))
            .collect()
    }

    /// Bind a new variable of type `ty`, stored in a new place: the frame
    /// record if it escapes.
    fn bind_var(&mut self, name: &str, ty: TypeId, escape: bool) -> Access {
        let access = self.tr.local(&self.types, ty, escape);
        self.bind(name, ty, true, access.clone());
        access
    }

    fn bind(
        &mut self,
        name: &str,
        ty: TypeId,
        assignable: bool,
        access: Access,
    ) {
        let entry = ValueEntry::Variable {
            ty,
            assignable,
            access,
        };
        self.venv.insert(name.into(), entry);
    }

    fn expr(&mut self, expr: &Expr) -> Result<ExpTy> {
        match expr {
            Expr::Nil => ExpTy::ok(TypeId::NIL, self.tr.nil()),
            Expr::Int(c) => ExpTy::ok(TypeId::INT, self.tr.int(*c)),
            Expr::Str(s, _) => ExpTy::ok(TypeId::STRING, self.tr.string(s)),
            Expr::Var(var) => {
                let (ty, place) = self.var(var)?;
                ExpTy::ok(ty, self.tr.read(place))
            }
            Expr::Op {
                left,
                oper,
                right,
                pos,
            } => {
                let left = self.expr(left)?;
                let right = self.expr(right)?;
                let joined =
                    self.types.actual(self.types.join(left.ty, right.ty));
                let joined = self.types.get(joined);
                ensure(operator_allows(*oper, joined), || {
                    Kind::InvalidOperands {
                        operator: *oper,
                        left: left.ty,
                        right: right.ty,
                    }
                    .at(*pos)
                })?;
                let kind = match joined {
                    Type::Int => Operands::Int,
                    Type::String => Operands::Str,
                    _ => Operands::Ptr,
                };
                let frag = self.tr.op(*oper, kind, left.frag, right.frag);
                ExpTy::ok(TypeId::INT, frag)
            }
            Expr::Call {
                function,
                args,
                pos,
            } => {
                let entry =
                    self.lookup_value(function, *pos, Kind::UndefinedFunction)?;
                let ValueEntry::Function {
                    params,
                    result,
                    callee,
                } = entry.clone()
                else {
                    return Err(Kind::NotFunction(function.clone()).at(*pos));
                };
                // Like SML's List.map, check every argument before comparing
                // arity and types. An argument error takes precedence.
                let (actual, frags): (Vec<_>, Vec<_>) = args
                    .iter()
                    .map(|arg| self.expr(arg).map(|e| (e.ty, e.frag)))
                    .collect::<Result<Vec<_>>>()?
                    .into_iter()
                    .unzip();
                let accepted = actual.len() == params.len()
                    && actual
                        .iter()
                        .zip(&params)
                        .all(|(&a, &e)| self.types.is_assignable(a, e));
                ensure(accepted, || {
                    Kind::ArgumentsMismatch {
                        function: function.clone(),
                        expected: params,
                        actual,
                    }
                    .at(*pos)
                })?;
                let result_ty = self.tr.ty(&self.types, result);
                ExpTy::ok(result, self.tr.call(callee, frags, result_ty))
            }
            Expr::Record {
                type_id,
                fields,
                pos,
            } => {
                let ty =
                    self.lookup_type(type_id, *pos, Kind::UndefinedRecord)?;
                let expected =
                    self.record_fields(ty, *pos, Kind::NotRecordType)?.to_vec();
                // ListPair.allEq checks each paired field before discovering
                // unequal lengths; unpaired initializer expressions are not
                // checked. This also determines the first diagnostic.
                let mut frags = vec![];
                for (field, (name, field_ty)) in fields.iter().zip(&expected) {
                    ensure(field.id == *name, || {
                        Kind::UnexpectedField {
                            expected: name.clone(),
                            actual: field.id.clone(),
                        }
                        .at(field.pos)
                    })?;
                    let value =
                        self.check_expr(&field.value, *field_ty, field.pos)?;
                    frags.push(value);
                }
                ensure(fields.len() == expected.len(), || {
                    Kind::RecordFieldCount {
                        expected: expected.len(),
                        actual: fields.len(),
                    }
                    .at(*pos)
                })?;
                let record_ty = self.value_ty(ty);
                ExpTy::ok(ty, self.tr.record(record_ty, frags))
            }
            Expr::Seq(items) => {
                let Some(((last, _), init)) = items.split_last() else {
                    return ExpTy::ok(TypeId::UNIT, Frag::unit());
                };
                let mut frags = vec![];
                for (expr, pos) in init {
                    let item = self.expr(expr)?;
                    if !self.types.is_assignable(item.ty, TypeId::UNIT) {
                        let warning = Kind::DroppedValue(item.ty).at(*pos);
                        self.warnings.push(warning);
                    }
                    frags.push(item.frag);
                }
                let last = self.expr(last)?;
                frags.push(last.frag);
                ExpTy::ok(last.ty, self.tr.seq(frags))
            }
            Expr::Assign { var, value, pos } => {
                self.check_assignable(var)?;
                let (expected, place) = self.var(var)?;
                let value = self.check_expr(value, expected, *pos)?;
                ExpTy::ok(TypeId::UNIT, self.tr.assign(place, value))
            }
            Expr::If {
                test,
                then_clause,
                else_clause,
                pos,
            } => {
                let test = self.check_expr(test, TypeId::INT, *pos)?;
                let then = self.expr(then_clause)?;
                let (else_type, els) = match else_clause {
                    Some(expr) => {
                        let els = self.expr(expr)?;
                        (els.ty, Some(els.frag))
                    }
                    None => (TypeId::UNIT, None),
                };
                let then_type = then.ty;
                let joined = self.types.join(then_type, else_type);
                ensure(self.types.actual(joined) != TypeId::ERROR, || {
                    Kind::BranchTypeMismatch {
                        then_type,
                        else_type,
                    }
                    .at(*pos)
                })?;
                let result = self.tr.ty(&self.types, joined);
                ExpTy::ok(joined, self.tr.if_(test, then.frag, els, result))
            }
            Expr::While { test, body, pos } => {
                // A `break` in the test leaves the enclosing loop, from
                // inside this one's IR loop if the test has statements.
                self.loops += 1;
                let test = self.check_expr(test, TypeId::INT, *pos);
                self.loops -= 1;
                let test = test?;
                let body = self.body(body, true)?;
                self.expect(body.ty, TypeId::UNIT, *pos)?;
                ExpTy::ok(TypeId::UNIT, self.tr.while_(test, body.frag))
            }
            Expr::For {
                iter_id,
                escape,
                iter_init,
                iter_end,
                body,
                pos,
            } => {
                // The loop variable and this loop's break target are only
                // in scope in the body, not in either bound.
                let lo = self.check_expr(iter_init, TypeId::INT, *pos)?;
                let hi = self.check_expr(iter_end, TypeId::INT, *pos)?;
                let (i, var, body) = self.with_scope(|this| {
                    let (i, var) = this.tr.for_var(*escape);
                    this.bind(iter_id, TypeId::INT, false, var.clone());
                    let body = this.body(body, true)?;
                    this.expect(body.ty, TypeId::UNIT, *pos)?;
                    Ok((i, var, body.frag))
                })?;
                let frag = self.tr.for_(i, &var, lo, hi, body);
                ExpTy::ok(TypeId::UNIT, frag)
            }
            Expr::Break(pos) => {
                ensure(self.in_loop, || Kind::BreakOutsideLoop.at(*pos))?;
                ExpTy::ok(TypeId::BREAK, self.tr.break_(self.loops))
            }
            Expr::Let { decs, body, .. } => self.with_scope(|this| {
                let mut frags = decs
                    .iter()
                    .map(|dec| this.declaration(dec))
                    .collect::<Result<Vec<_>>>()?;
                let body = this.expr(body)?;
                frags.push(body.frag);
                ExpTy::ok(body.ty, this.tr.seq(frags))
            }),
            Expr::Array {
                type_id,
                size,
                init,
                pos,
            } => {
                let ty =
                    self.lookup_type(type_id, *pos, Kind::UndefinedArray)?;
                let element =
                    self.array_element(ty, *pos, Kind::NotArrayType)?;
                // The reference checks both expressions before comparing
                // their types, preserving diagnostics from init.
                let size = self.expr(size)?;
                let init = self.expr(init)?;
                self.expect(size.ty, TypeId::INT, *pos)?;
                self.expect(init.ty, element, *pos)?;
                let (array_ty, element) =
                    (self.value_ty(ty), self.value_ty(element));
                let frag =
                    self.tr.array(array_ty, element, size.frag, init.frag);
                ExpTy::ok(ty, frag)
            }
        }
    }

    /// The type of a variable, and where it is.
    fn var(&mut self, var: &Var) -> Result<(TypeId, Place)> {
        match var {
            Var::Simple(name, pos) => {
                match self.lookup_value(name, *pos, Kind::UndefinedVariable)? {
                    ValueEntry::Variable { ty, access, .. } => {
                        Ok((*ty, Place::Var(access.clone())))
                    }
                    ValueEntry::Function { .. } => {
                        Err(Kind::NotVariable(name.clone()).at(*pos))
                    }
                }
            }
            Var::Field(base, name, pos) => {
                let (ty, place) = self.var(base)?;
                let (k, field_ty) = self
                    .record_fields(ty, *pos, Kind::ExpectedRecord)?
                    .iter()
                    .enumerate()
                    .find(|(_, (field, _))| field == name)
                    .map(|(k, &(_, ty))| (k as u32, ty))
                    .ok_or_else(|| Kind::MissingField(name.clone()).at(*pos))?;
                let base = self.tr.read(place);
                let (base_ty, value_ty) =
                    (self.value_ty(ty), self.value_ty(field_ty));
                let place = self.tr.field_var(base, base_ty, k, value_ty);
                Ok((field_ty, place))
            }
            Var::Subscript(base, index, pos) => {
                let (ty, place) = self.var(base)?;
                let element =
                    self.array_element(ty, *pos, Kind::ExpectedArray)?;
                let index = self.check_expr(index, TypeId::INT, *pos)?;
                let base = self.tr.read(place);
                let (base_ty, value_ty) =
                    (self.value_ty(ty), self.value_ty(element));
                let place =
                    self.tr.subscript_var(base, base_ty, index, value_ty);
                Ok((element, place))
            }
        }
    }

    /// A for loop variable is always a simple variable, so only that case
    /// needs the check.
    fn check_assignable(&self, var: &Var) -> Result<()> {
        if let Var::Simple(name, pos) = var
            && let Some(ValueEntry::Variable { assignable, .. }) =
                self.venv.get(name)
            && !assignable
        {
            return Err(Kind::CannotAssignLoopVariable(name.clone()).at(*pos));
        }
        Ok(())
    }

    /// A declaration, and the IR of a variable's initialization.
    fn declaration(&mut self, dec: &Declaration) -> Result<Frag> {
        match dec {
            Declaration::Var(var) => self.var_dec(var),
            Declaration::Type(decs) => {
                self.type_group(decs)?;
                Ok(Frag::unit())
            }
            Declaration::Function(decs) => {
                self.function_group(decs)?;
                Ok(Frag::unit())
            }
        }
    }

    fn var_dec(&mut self, var: &VarDec) -> Result<Frag> {
        // The initializer sees the previous binding of this name.
        let init = self.expr(&var.init)?;
        let ty = match (&var.type_id, init.ty) {
            (Some((name, pos)), _) => {
                self.lookup_type(name, *pos, Kind::UndefinedVariableType)?
            }
            (None, TypeId::NIL) => return Err(Kind::AmbiguousNil.at(var.pos)),
            (None, TypeId::UNIT) => {
                let warning = Kind::UnitVariable(var.name.clone()).at(var.pos);
                self.warnings.push(warning);
                TypeId::UNIT
            }
            (None, ty) => ty,
        };
        self.expect(init.ty, ty, var.pos)?;
        let access = self.bind_var(&var.name, ty, var.escape);
        Ok(self.tr.var_dec(&access, init.frag))
    }

    fn ast_type(&mut self, ty: &Ty) -> Result<TypeId> {
        match ty {
            Ty::Name(name, pos) => {
                self.lookup_type(name, *pos, Kind::UndefinedType)
            }
            Ty::Array(name, pos) => {
                let element =
                    self.lookup_type(name, *pos, Kind::UndefinedType)?;
                Ok(self.types.insert(Type::Array(element)))
            }
            Ty::Record(fields) => {
                check_fields(fields, DuplicateKind::Field)?;
                let names = fields.iter().map(|field| field.name.clone());
                let fields = names.zip(self.field_types(fields)?).collect();
                Ok(self.types.insert(Type::Record(fields)))
            }
        }
    }

    fn type_group(&mut self, decs: &[TypeDec]) -> Result<()> {
        check_duplicates(
            DuplicateKind::Type,
            decs.iter().map(|dec| (dec.id.as_str(), dec.pos)),
        )?;
        let headers =
            self.types.new_names(decs.iter().map(|dec| dec.id.clone()));
        for (dec, &header) in decs.iter().zip(&headers) {
            self.tenv.insert(dec.id.clone(), header);
        }
        for (dec, &header) in decs.iter().zip(&headers) {
            let target = self.ast_type(&dec.value)?;
            self.types.define_name(header, target);
        }
        let cycle = headers.iter().find_map(|&id| self.types.alias_cycle(id));
        if let Some(member) = cycle {
            self.types.define_name(member, TypeId::ERROR);
            let index = headers.iter().position(|&id| id == member).unwrap();
            let dec = &decs[index];
            return Err(Kind::IllegalTypeCycle(dec.id.clone()).at(dec.pos));
        }
        Ok(())
    }

    fn signature(&self, dec: &FuncDec) -> Result<(Vec<TypeId>, TypeId)> {
        let params = self.field_types(&dec.params)?;
        let result = match &dec.return_type {
            Some((name, pos)) => {
                self.lookup_type(name, *pos, Kind::UndefinedType)?
            }
            None => TypeId::UNIT,
        };
        Ok((params, result))
    }

    fn function_group(&mut self, decs: &[FuncDec]) -> Result<()> {
        check_duplicates(
            DuplicateKind::Function,
            decs.iter().map(|dec| (dec.name.as_str(), dec.pos)),
        )?;
        for dec in decs {
            check_fields(&dec.params, DuplicateKind::Parameter)?;
        }
        let signatures = decs
            .iter()
            .map(|dec| self.signature(dec))
            .collect::<Result<Vec<_>>>()?;
        let mut callees = vec![];
        for (dec, (params, result)) in decs.iter().zip(signatures.clone()) {
            let callee = self.tr.new_fun();
            callees.push(callee);
            let entry = ValueEntry::Function {
                params,
                result,
                callee,
            };
            self.venv.insert(dec.name.clone(), entry);
        }
        let groups = decs.iter().zip(&signatures).zip(callees);
        for ((dec, (params, result)), callee) in groups {
            self.tr.begin_fun();
            let body = self.with_scope(|this| {
                for (param, &ty) in dec.params.iter().zip(params) {
                    let access = this.tr.param(&this.types, ty, param.escape);
                    this.bind(&param.name, ty, true, access);
                }
                // A nested function cannot break out of its caller's loop.
                let body = this.body(&dec.body, false)?;
                let actual = body.ty;
                ensure(this.types.is_assignable(actual, *result), || {
                    let kind = match dec.return_type {
                        None => Kind::ProcedureBodyMismatch(actual),
                        Some(_) => Kind::FunctionBodyMismatch {
                            expected: *result,
                            actual,
                        },
                    };
                    kind.at(dec.pos)
                })?;
                Ok(body.frag)
            })?;
            let result = self.tr.ty(&self.types, *result);
            self.tr.end_fun(callee, body, result);
        }
        Ok(())
    }
}

/// SML's `if ok then () else ErrorMsg.error ...`, stopping at the error.
fn ensure(ok: bool, error: impl FnOnce() -> Diagnostic) -> Result<()> {
    if ok { Ok(()) } else { Err(error()) }
}

/// SML's `checkOp`: every operator applies to integers, comparisons also to
/// strings, and only equality to records and arrays.
fn operator_allows(oper: Opcode, ty: &Type) -> bool {
    use Opcode::*;
    match ty {
        Type::Int => true,
        Type::String => matches!(oper, Eq | Neq | Lt | Le | Gt | Ge),
        Type::Record(_) | Type::Array(_) => matches!(oper, Eq | Neq),
        _ => false,
    }
}

fn check_duplicates<'a>(
    kind: DuplicateKind,
    names: impl IntoIterator<Item = (&'a str, Pos)>,
) -> Result<()> {
    let mut seen = HashSet::new();
    names.into_iter().try_for_each(|(name, pos)| {
        ensure(seen.insert(name), || {
            Kind::Duplicate {
                kind,
                name: name.into(),
            }
            .at(pos)
        })
    })
}

fn check_fields(fields: &[Field], kind: DuplicateKind) -> Result<()> {
    check_duplicates(
        kind,
        fields.iter().map(|field| (field.name.as_str(), field.pos)),
    )
}
