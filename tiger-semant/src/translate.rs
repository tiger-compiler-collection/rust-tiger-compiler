// SPDX-License-Identifier: LicenseRef-MITNC-1.0

//! Translation to the IR of `tiger-opt` (Appel's Translate, chapter 7).
//! The table at the top of `tiger_opt::tiger` shows the IR of each
//! construct.

use std::collections::HashMap;
use std::mem;

use tiger_ast::ast::Opcode;
use tiger_opt::ir::{
    Addr, Alloc, Arg, Args, BinOp, Dst, Exp, Fun, FunId, Lib, PExp, Prog, Rt,
    Stm, Temp,
};
use tiger_opt::shape::{Cert, FunTys, Shape, Ty};
use tiger_opt::tiger::{mk_for, mk_ge, mk_gt, mk_ptr_ne, mk_while_pre};

use crate::types::{Type, TypeId, TypeStore};

/// The value of a fragment, once its statements have run.
#[derive(Debug)]
pub(crate) enum Val {
    Int(Exp),
    /// A pointer of this type: a string, a record or an array.
    Ptr(PExp, Ty),
    /// `nil`, which has every record type.
    Nil,
    /// No value: `()`, an assignment, a loop, a call of a procedure.
    Unit,
    /// Control does not get here: the statements end in a `break`, or the
    /// fragment is dead code after one (an expression of type `BREAK`).
    Never,
}

/// A lowered expression: statements, then a pure value.
///
/// In the IR, a call is a statement, not an expression. The calls of an
/// expression go into `pre`.
#[derive(Debug)]
pub(crate) struct Frag {
    pub pre: Vec<Stm>,
    pub val: Val,
}

impl Frag {
    pub fn of(val: Val) -> Self {
        Frag { pre: vec![], val }
    }

    pub fn unit() -> Self {
        Frag::of(Val::Unit)
    }

    fn never(pre: Vec<Stm>) -> Self {
        Frag {
            pre,
            val: Val::Never,
        }
    }
}

/// Where a variable lives.
#[derive(Debug, Clone)]
pub(crate) enum Access {
    Int(Temp),
    Ptr(Temp, Ty),
    /// An escaping variable: a field of the frame record of the function
    /// at `depth` (main is 0).
    Frame {
        depth: usize,
        field: u32,
        ty: Ty,
    },
    /// A variable of type `unit` has no storage.
    Unit,
    /// Nor has one of type `BREAK`: its initializer never finishes.
    Never,
}

/// What a call calls.
#[derive(Debug, Clone, Copy)]
pub(crate) enum Callee {
    Rt(Rt),
    /// Function `id`, declared in the function at `depth`, whose frame
    /// record is its static link.
    Fun {
        id: FunId,
        depth: usize,
    },
}

/// A variable, as the target of an assignment or to be read.
pub(crate) enum Place {
    Var(Access),
    /// A field of a record or an element of an array, after `pre`.
    Mem {
        pre: Vec<Stm>,
        base: PExp,
        base_ty: Ty,
        sel: Sel,
        ty: Ty,
    },
    /// Dead code: the index ends in a `break`.
    Never(Vec<Stm>),
}

pub(crate) enum Sel {
    Field(u32),
    Elem(Exp),
}

/// The operands of a binary operator, by the type the checker joined.
#[derive(Clone, Copy)]
pub(crate) enum Operands {
    Int,
    Str,
    /// Records and arrays, and `nil`.
    Ptr,
}

/// The static link: pointer temporary 0 and parameter 0 of each function.
/// It points to the frame record of the function that contains the
/// declaration.
const LINK: Temp = 0;

/// A function being lowered, or main.
///
/// Its frame record holds the static link in field 0 (main has none). The
/// escaping parameters and variables follow, in the order of declaration.
#[derive(Default)]
struct Level {
    ints: Temp,
    /// The type of each pointer temporary.
    ptrs: Vec<Ty>,
    /// The parameters and their types, the static link first (main has
    /// none).
    params: Vec<(Dst, Ty)>,
    /// The shape of the frame record, once anything needs its type.
    shape: Option<u32>,
    /// The temporary that points to the frame record, once anything uses
    /// it: then the function makes the record on entry.
    fp: Option<Temp>,
    /// The fields of the frame record, and where their initial values are:
    /// the static link and the escaping parameters have theirs, and each
    /// variable holds a placeholder until it is declared.
    fields: Vec<(Ty, Option<Dst>)>,
}

/// The program and its certificate, as the translation makes them.
///
/// Each function numbers its integer and pointer temporaries separately,
/// from 0. The certificate gives the type of each pointer temporary.
#[derive(Default)]
pub(crate) struct Translate {
    strs: Vec<Vec<u8>>,
    str_ids: HashMap<Vec<u8>, u32>,
    /// The shapes; a frame record's is filled when its function ends.
    shapes: Vec<Option<Shape>>,
    shape_ids: HashMap<TypeId, u32>,
    /// The function being lowered is last; main is first, at depth 0.
    levels: Vec<Level>,
    /// The functions and their types, filled when each ends.
    funs: Vec<Option<(Fun, FunTys)>>,
}

impl Translate {
    pub fn new() -> Self {
        Translate {
            levels: vec![Level::default()],
            ..Translate::default()
        }
    }

    // ----- tables -------------------------------------------------------

    fn level(&mut self) -> &mut Level {
        self.levels.last_mut().unwrap()
    }

    fn int_temp(&mut self) -> Temp {
        let level = self.level();
        level.ints += 1;
        level.ints - 1
    }

    fn ptr_temp(&mut self, ty: Ty) -> Temp {
        let level = self.level();
        level.ptrs.push(ty);
        (level.ptrs.len() - 1) as Temp
    }

    /// A new temporary for a value of type `ty`.
    fn dst(&mut self, ty: Ty) -> Dst {
        match ty {
            Ty::Int => Dst::Int(self.int_temp()),
            _ => Dst::Ptr(self.ptr_temp(ty)),
        }
    }

    /// Storage for a new variable of type `ty`: a field of the frame
    /// record if it escapes.
    pub fn local(
        &mut self,
        types: &TypeStore,
        ty: TypeId,
        escape: bool,
    ) -> Access {
        match self.ty(types, ty) {
            Some(ty) if escape => self.frame_field(ty, None),
            Some(Ty::Int) => Access::Int(self.int_temp()),
            Some(ty) => Access::Ptr(self.ptr_temp(ty), ty),
            None if types.actual(ty) == TypeId::BREAK => Access::Never,
            None => Access::Unit,
        }
    }

    /// The certificate's type of values of type `id`: `None` for `unit`,
    /// `nil` and `BREAK`, which no temporary holds.
    pub fn ty(&mut self, types: &TypeStore, id: TypeId) -> Option<Ty> {
        let id = types.actual(id);
        match types.get(id) {
            Type::Int => Some(Ty::Int),
            Type::String => Some(Ty::Str),
            Type::Record(_) | Type::Array(_) => {
                Some(Ty::Ref(self.shape(types, id)))
            }
            _ => None,
        }
    }

    /// The number of the shape of record or array type `id`, an actual
    /// type.  A type can refer to itself, so its number is taken before
    /// its fields are.
    fn shape(&mut self, types: &TypeStore, id: TypeId) -> u32 {
        if let Some(&k) = self.shape_ids.get(&id) {
            return k;
        }
        let k = self.shapes.len() as u32;
        self.shape_ids.insert(id, k);
        self.shapes.push(None);
        let mut ty = |id| self.ty(types, id).unwrap_or(Ty::Int);
        let shape = match types.get(id) {
            Type::Record(fields) => {
                Shape::Record(fields.iter().map(|&(_, f)| ty(f)).collect())
            }
            Type::Array(element) => Shape::Array(ty(*element)),
            _ => unreachable!("only records and arrays have shapes"),
        };
        self.shapes[k as usize] = Some(shape);
        k
    }

    // ----- functions and frames -----------------------------------------

    /// The depth of the function being lowered: 0 for main.
    pub fn depth(&self) -> usize {
        self.levels.len() - 1
    }

    /// The shape of the frame record of the function at `depth`.
    fn frame_shape(&mut self, depth: usize) -> u32 {
        if let Some(k) = self.levels[depth].shape {
            return k;
        }
        let k = self.shapes.len() as u32;
        self.shapes.push(None);
        self.levels[depth].shape = Some(k);
        k
    }

    /// The temporary that points to the frame record of the function
    /// being lowered.
    fn fp(&mut self) -> Temp {
        if let Some(fp) = self.level().fp {
            return fp;
        }
        let shape = self.frame_shape(self.depth());
        let fp = self.ptr_temp(Ty::Ref(shape));
        self.level().fp = Some(fp);
        fp
    }

    /// A new field of type `ty` of the frame record of the function being
    /// lowered, starting with the value of `init`, or a placeholder.
    fn frame_field(&mut self, ty: Ty, init: Option<Dst>) -> Access {
        let depth = self.depth();
        let fields = &mut self.level().fields;
        fields.push((ty, init));
        let field = (fields.len() - 1) as u32;
        Access::Frame { depth, field, ty }
    }

    /// A pointer to the frame record of the function at `depth`: the one
    /// being lowered, or one it is nested in, found by loading field 0, the
    /// static link, of each frame record in between.
    fn frame_ptr(&mut self, depth: usize) -> PExp {
        let here = self.depth();
        if depth == here {
            return PExp::Temp(self.fp());
        }
        (depth + 1..here).fold(PExp::Temp(LINK), |p, _| {
            PExp::Load(Box::new(Addr::Field(p, 0)))
        })
    }

    /// A new function, declared in the one being lowered.
    pub fn new_fun(&mut self) -> Callee {
        self.funs.push(None);
        let id = (self.funs.len() - 1) as FunId;
        let depth = self.depth();
        Callee::Fun { id, depth }
    }

    /// Lower the body of a function declared in the one being lowered,
    /// with temporaries of its own, the static link first.
    pub fn begin_fun(&mut self) {
        let shape = self.frame_shape(self.depth());
        let link = Ty::Ref(shape);
        self.levels.push(Level {
            ptrs: vec![link],
            params: vec![(Dst::Ptr(LINK), link)],
            fields: vec![(link, Some(Dst::Ptr(LINK)))],
            ..Level::default()
        });
    }

    /// A parameter of type `ty` of the function being lowered: a field of
    /// its frame record if it escapes, holding the argument.
    pub fn param(
        &mut self,
        types: &TypeStore,
        ty: TypeId,
        escape: bool,
    ) -> Access {
        let ty = self.ty(types, ty).expect("a parameter has a value");
        let d = self.dst(ty);
        self.level().params.push((d, ty));
        if escape {
            self.frame_field(ty, Some(d))
        } else {
            dst_access(d, ty)
        }
    }

    /// End the function that `callee` names, whose body is `body`, with a
    /// result of type `result`, if any.  A procedure returns `0`.
    pub fn end_fun(&mut self, callee: Callee, body: Frag, result: Option<Ty>) {
        let Callee::Fun { id, .. } = callee else {
            unreachable!("a Tiger function")
        };
        let mut pre = self.enter_frame();
        pre.extend(body.pre);
        let result_ty = result.unwrap_or(Ty::Int);
        let value = match body.val {
            Val::Never => self.zero(result_ty),
            Val::Unit => Arg::Int(Exp::Const(0)),
            val => arg(val),
        };
        let level = self.end_level();
        let (params, param_tys) = level.params.into_iter().unzip();
        let fun = Fun {
            params,
            body: stm(pre),
            result: value,
        };
        let tys = FunTys {
            params: param_tys,
            ptrs: level.ptrs,
            result: result_ty,
        };
        self.funs[id as usize] = Some((fun, tys));
    }

    /// The statements that make the frame record of the function being
    /// lowered on entry, if anything uses it.
    fn enter_frame(&mut self) -> Vec<Stm> {
        let Some(fp) = self.level().fp else {
            return vec![];
        };
        let fields = self.level().fields.clone();
        let values = fields
            .into_iter()
            .map(|(ty, init)| match init {
                Some(d) => dst_arg(d),
                None => self.zero(ty),
            })
            .collect();
        let alloc = Rt::Alloc(Alloc::Record);
        vec![Stm::RtCall(Some(Dst::Ptr(fp)), alloc, args(values))]
    }

    /// A placeholder of type `ty`, never read: `0`, `nil` for a record, and
    /// for a string or an array a new pointer temporary, never assigned.
    fn zero(&mut self, ty: Ty) -> Arg {
        match ty {
            Ty::Int => Arg::Int(Exp::Const(0)),
            Ty::Ref(r)
                if matches!(
                    self.shapes[r as usize],
                    Some(Shape::Record(_))
                ) =>
            {
                Arg::Ptr(PExp::Nil)
            }
            _ => Arg::Ptr(PExp::Temp(self.ptr_temp(ty))),
        }
    }

    /// Leave the function being lowered, filling the shape of its frame
    /// record.
    fn end_level(&mut self) -> Level {
        let level = self.levels.pop().unwrap();
        if let Some(k) = level.shape {
            let tys = level.fields.iter().map(|&(ty, _)| ty).collect();
            self.shapes[k as usize] = Some(Shape::Record(tys));
        }
        level
    }

    /// The program whose main statement is `body`, and its certificate.
    pub fn finish(mut self, body: Frag) -> (Prog, Cert) {
        let mut pre = self.enter_frame();
        pre.extend(body.pre);
        self.discard(&mut pre, body.val);
        let main = self.end_level();
        let shapes = self.shapes.into_iter().map(Option::unwrap).collect();
        let (funs, fun_tys) = self.funs.into_iter().map(Option::unwrap).unzip();
        let prog = Prog {
            strs: self.strs,
            funs,
            main: stm(pre),
        };
        let cert = Cert {
            shapes,
            funs: fun_tys,
            main: main.ptrs,
        };
        (prog, cert)
    }

    // ----- values -------------------------------------------------------

    /// Run the statements of each fragment, left to right, and return
    /// their values, saving each value whose operand is followed by
    /// statements; or, if one does not finish, the statements up to it.
    fn operands(
        &mut self,
        frags: Vec<Frag>,
    ) -> Result<(Vec<Stm>, Vec<Val>), Vec<Stm>> {
        let mut pre = vec![];
        let mut vals: Vec<Val> = vec![];
        let mut saved = 0;
        for frag in frags {
            if !frag.pre.is_empty() {
                for val in &mut vals[saved..] {
                    self.save(&mut pre, val);
                }
                saved = vals.len();
                pre.extend(frag.pre);
            }
            match frag.val {
                Val::Never => return Err(pre),
                val => vals.push(val),
            }
        }
        Ok((pre, vals))
    }

    /// Keep `val` in a new temporary, unless it is a constant.
    fn save(&mut self, pre: &mut Vec<Stm>, val: &mut Val) {
        match val {
            Val::Int(e) => *e = self.save_int(pre, mem::replace(e, NOTHING)),
            Val::Ptr(p, ty) => {
                *p = self.save_ptr(pre, mem::replace(p, PExp::Nil), *ty);
            }
            Val::Nil | Val::Unit | Val::Never => {}
        }
    }

    fn save_int(&mut self, pre: &mut Vec<Stm>, e: Exp) -> Exp {
        if let Exp::Const(_) = e {
            return e;
        }
        let t = self.int_temp();
        pre.push(Stm::Move(t, e));
        Exp::Temp(t)
    }

    fn save_ptr(&mut self, pre: &mut Vec<Stm>, p: PExp, ty: Ty) -> PExp {
        if let PExp::Nil | PExp::Str(_) = p {
            return p;
        }
        let t = self.ptr_temp(ty);
        pre.push(Stm::PMove(t, p));
        PExp::Temp(t)
    }

    /// Evaluate a value that is not used, if evaluating it may fault.
    fn discard(&mut self, pre: &mut Vec<Stm>, val: Val) {
        match val {
            Val::Int(Exp::Const(_) | Exp::Temp(_)) => {}
            Val::Int(e) => {
                let t = self.int_temp();
                pre.push(Stm::Move(t, e));
            }
            Val::Ptr(p @ PExp::Load(_), ty) => {
                let t = self.ptr_temp(ty);
                pre.push(Stm::PMove(t, p));
            }
            Val::Ptr(..) | Val::Nil | Val::Unit | Val::Never => {}
        }
    }

    /// A statement for a branch or a body: its statements, then its value
    /// put in `dst`, or discarded.
    fn block(&mut self, frag: Frag, dst: Option<Dst>) -> Stm {
        let mut pre = frag.pre;
        match (dst, frag.val) {
            (_, Val::Never) => {}
            (Some(d), val) => pre.push(put(d, val)),
            (None, val) => self.discard(&mut pre, val),
        }
        stm(pre)
    }

    // ----- constructs ---------------------------------------------------

    pub fn int(&mut self, c: i64) -> Frag {
        Frag::of(Val::Int(Exp::Const(c)))
    }

    /// String literal `s`: one entry of the table for each distinct one.
    pub fn string(&mut self, s: &[u8]) -> Frag {
        let k = match self.str_ids.get(s) {
            Some(&k) => k,
            None => {
                let k = self.strs.len() as u32;
                self.strs.push(s.to_vec());
                self.str_ids.insert(s.to_vec(), k);
                k
            }
        };
        Frag::of(Val::Ptr(PExp::Str(k), Ty::Str))
    }

    pub fn nil(&mut self) -> Frag {
        Frag::of(Val::Nil)
    }

    pub fn break_(&mut self, level: u32) -> Frag {
        Frag::never(vec![Stm::Break(level)])
    }

    /// `left op right`, on operands of the kind the checker found.
    pub fn op(
        &mut self,
        op: Opcode,
        kind: Operands,
        left: Frag,
        right: Frag,
    ) -> Frag {
        let (mut pre, vals) = match self.operands(vec![left, right]) {
            Ok(x) => x,
            Err(pre) => return Frag::never(pre),
        };
        let [a, b] = <[Val; 2]>::try_from(vals).unwrap();
        let e = match kind {
            Operands::Int => int_op(op, int_exp(a), int_exp(b)),
            Operands::Ptr => {
                let (p, q) = (ptr_exp(a), ptr_exp(b));
                match op {
                    Opcode::Eq => Exp::PtrEq(Box::new(p), Box::new(q)),
                    Opcode::Neq => mk_ptr_ne(p, q),
                    _ => unreachable!("records are only compared for equality"),
                }
            }
            Operands::Str => {
                let lib = match op {
                    Opcode::Eq | Opcode::Neq => Lib::StringEq,
                    _ => Lib::StringCmp,
                };
                let t = self.int_temp();
                let args =
                    args(vec![Arg::Ptr(ptr_exp(a)), Arg::Ptr(ptr_exp(b))]);
                pre.push(Stm::RtCall(Some(Dst::Int(t)), Rt::Lib(lib), args));
                match op {
                    Opcode::Eq => Exp::Temp(t),
                    Opcode::Neq => bin(BinOp::Eq, Exp::Temp(t), Exp::Const(0)),
                    _ => int_op(op, Exp::Temp(t), Exp::Const(0)),
                }
            }
        };
        Frag {
            pre,
            val: Val::Int(e),
        }
    }

    /// A call of the runtime or of a Tiger function, with a result of type
    /// `result`, if any.
    pub fn call(
        &mut self,
        callee: Callee,
        frags: Vec<Frag>,
        result: Option<Ty>,
    ) -> Frag {
        let (mut pre, vals) = match self.operands(frags) {
            Ok(x) => x,
            Err(pre) => return Frag::never(pre),
        };
        let mut values: Vec<Arg> = vals.into_iter().map(arg).collect();
        let dst = result.map(|ty| self.dst(ty));
        pre.push(match callee {
            Callee::Rt(rt) => Stm::RtCall(dst, rt, args(values)),
            Callee::Fun { id, depth } => {
                values.insert(0, Arg::Ptr(self.frame_ptr(depth)));
                Stm::Call(dst, id, args(values))
            }
        });
        let val = match (dst, result) {
            (Some(d), Some(ty)) => dst_val(d, ty),
            _ => Val::Unit,
        };
        Frag { pre, val }
    }

    /// A new record of type `ty` with these field values.
    pub fn record(&mut self, ty: Ty, fields: Vec<Frag>) -> Frag {
        let (mut pre, vals) = match self.operands(fields) {
            Ok(x) => x,
            Err(pre) => return Frag::never(pre),
        };
        let t = self.ptr_temp(ty);
        let args = args(vals.into_iter().map(arg).collect());
        let alloc = Rt::Alloc(Alloc::Record);
        pre.push(Stm::RtCall(Some(Dst::Ptr(t)), alloc, args));
        Frag {
            pre,
            val: Val::Ptr(PExp::Temp(t), ty),
        }
    }

    /// A new array of type `ty`, of `size` copies of `init`, an `element`.
    pub fn array(
        &mut self,
        ty: Ty,
        element: Ty,
        size: Frag,
        init: Frag,
    ) -> Frag {
        let (mut pre, vals) = match self.operands(vec![size, init]) {
            Ok(x) => x,
            Err(pre) => return Frag::never(pre),
        };
        let kind = match element {
            Ty::Int => Alloc::Array,
            _ => Alloc::ArrayPtr,
        };
        let t = self.ptr_temp(ty);
        let args = args(vals.into_iter().map(arg).collect());
        pre.push(Stm::RtCall(Some(Dst::Ptr(t)), Rt::Alloc(kind), args));
        Frag {
            pre,
            val: Val::Ptr(PExp::Temp(t), ty),
        }
    }

    /// `(e1; ...; en)`: the value of the last.
    pub fn seq(&mut self, frags: Vec<Frag>) -> Frag {
        let mut pre = vec![];
        let mut last = Val::Unit;
        for frag in frags {
            self.discard(&mut pre, mem::replace(&mut last, Val::Unit));
            pre.extend(frag.pre);
            match frag.val {
                Val::Never => return Frag::never(pre),
                val => last = val,
            }
        }
        Frag { pre, val: last }
    }

    /// `if test then a else b`, with a result of type `result`, if any.
    /// Without one, the value is `nil` if a branch is `nil` (both are, or
    /// break), and nothing otherwise.
    pub fn if_(
        &mut self,
        test: Frag,
        a: Frag,
        b: Option<Frag>,
        result: Option<Ty>,
    ) -> Frag {
        let mut pre = test.pre;
        let c = match test.val {
            Val::Never => return Frag::never(pre),
            val => int_exp(val),
        };
        let b = b.unwrap_or_else(Frag::unit);
        let never = matches!((&a.val, &b.val), (Val::Never, Val::Never));
        let nil = matches!(a.val, Val::Nil) || matches!(b.val, Val::Nil);
        let dst = result.map(|ty| self.dst(ty));
        let (a, b) = (self.block(a, dst), self.block(b, dst));
        pre.push(Stm::If(c, Box::new(a), Box::new(b)));
        let val = match (dst, result) {
            _ if never => Val::Never,
            (Some(d), Some(ty)) => dst_val(d, ty),
            _ if nil => Val::Nil,
            _ => Val::Unit,
        };
        Frag { pre, val }
    }

    /// `while test do body`.  A `break` in `test` belongs to the enclosing
    /// loop, so the checker lowers `test` one IR loop deeper: with
    /// statements, the test runs inside the `while`'s own IR loop
    /// (`mk_while_pre`); without, it has no `break`.
    pub fn while_(&mut self, test: Frag, body: Frag) -> Frag {
        let body = self.block(body, None);
        let stm = match test.val {
            Val::Never => mk_while_pre(stm(test.pre), Exp::Const(0), body),
            val if test.pre.is_empty() => {
                Stm::While(int_exp(val), Box::new(body))
            }
            val => mk_while_pre(stm(test.pre), int_exp(val), body),
        };
        Frag {
            pre: vec![stm],
            val: Val::Unit,
        }
    }

    /// The counter of a `for` loop, a new integer temporary, and where the
    /// body reads the loop variable: the counter itself, or, if it escapes,
    /// a field of the frame record.
    pub fn for_var(&mut self, escape: bool) -> (Temp, Access) {
        let i = self.int_temp();
        let var = if escape {
            self.frame_field(Ty::Int, None)
        } else {
            Access::Int(i)
        };
        (i, var)
    }

    /// `for var := lo to hi do body`, counting in `i`, from `for_var`.  Its
    /// bounds are outside the loop.  An escaping variable gets the counter
    /// at the start of each iteration.
    pub fn for_(
        &mut self,
        i: Temp,
        var: &Access,
        lo: Frag,
        hi: Frag,
        body: Frag,
    ) -> Frag {
        let (mut pre, vals) = match self.operands(vec![lo, hi]) {
            Ok(x) => x,
            Err(pre) => return Frag::never(pre),
        };
        let [lo, hi] = <[Val; 2]>::try_from(vals).unwrap();
        let h = self.int_temp();
        let mut stms = vec![];
        if let Access::Frame { .. } = var {
            self.store_var(&mut stms, var, Val::Int(Exp::Temp(i)));
        }
        stms.push(self.block(body, None));
        pre.push(mk_for(i, h, int_exp(lo), int_exp(hi), stm(stms)));
        Frag {
            pre,
            val: Val::Unit,
        }
    }

    /// `var x := init`, with `x` stored at `access`.
    pub fn var_dec(&mut self, access: &Access, init: Frag) -> Frag {
        let mut pre = init.pre;
        match init.val {
            Val::Never => return Frag::never(pre),
            val => self.store_var(&mut pre, access, val),
        }
        Frag {
            pre,
            val: Val::Unit,
        }
    }

    fn store_var(&mut self, pre: &mut Vec<Stm>, access: &Access, val: Val) {
        match *access {
            Access::Int(t) => pre.push(Stm::Move(t, int_exp(val))),
            Access::Ptr(t, _) => pre.push(Stm::PMove(t, ptr_exp(val))),
            Access::Frame { depth, field, .. } => {
                let place = Addr::Field(self.frame_ptr(depth), field);
                pre.push(Stm::Store(place, arg(val)));
            }
            Access::Unit | Access::Never => self.discard(pre, val),
        }
    }

    // ----- variables ----------------------------------------------------

    /// Field `k`, of type `ty`, of the record `base` of type `base_ty`.
    pub fn field_var(
        &mut self,
        base: Frag,
        base_ty: Ty,
        k: u32,
        ty: Ty,
    ) -> Place {
        match base.val {
            Val::Never => Place::Never(base.pre),
            val => Place::Mem {
                pre: base.pre,
                base: ptr_exp(val),
                base_ty,
                sel: Sel::Field(k),
                ty,
            },
        }
    }

    /// Element `index`, of type `ty`, of the array `base` of type
    /// `base_ty`.
    pub fn subscript_var(
        &mut self,
        base: Frag,
        base_ty: Ty,
        index: Frag,
        ty: Ty,
    ) -> Place {
        let (pre, vals) = match self.operands(vec![base, index]) {
            Ok(x) => x,
            Err(pre) => return Place::Never(pre),
        };
        let [base, index] = <[Val; 2]>::try_from(vals).unwrap();
        Place::Mem {
            pre,
            base: ptr_exp(base),
            base_ty,
            sel: Sel::Elem(int_exp(index)),
            ty,
        }
    }

    /// The value of a variable.
    pub fn read(&mut self, place: Place) -> Frag {
        match place {
            Place::Var(Access::Int(t)) => Frag::of(Val::Int(Exp::Temp(t))),
            Place::Var(Access::Ptr(t, ty)) => {
                Frag::of(Val::Ptr(PExp::Temp(t), ty))
            }
            Place::Var(Access::Frame { depth, field, ty }) => {
                let place = Addr::Field(self.frame_ptr(depth), field);
                Frag::of(load(place, ty))
            }
            Place::Var(Access::Unit) => Frag::unit(),
            Place::Var(Access::Never) => Frag::never(vec![]),
            Place::Mem {
                pre, base, sel, ty, ..
            } => Frag {
                pre,
                val: load(addr(base, sel), ty),
            },
            Place::Never(pre) => Frag::never(pre),
        }
    }

    /// `place := value`.  The place comes first, as the manual says: with
    /// statements in `value`, a field or element is found, and checked for
    /// `nil` and the bounds, before them.  The check is a load of the place
    /// into a temporary that is not used.
    pub fn assign(&mut self, place: Place, value: Frag) -> Frag {
        let pre = match place {
            Place::Never(pre) => return Frag::never(pre),
            Place::Var(access) => {
                let mut pre = value.pre;
                match value.val {
                    Val::Never => return Frag::never(pre),
                    val => self.store_var(&mut pre, &access, val),
                }
                pre
            }
            Place::Mem {
                mut pre,
                base,
                base_ty,
                sel,
                ty,
            } if !value.pre.is_empty() => {
                let base = self.save_ptr(&mut pre, base, base_ty);
                let sel = match sel {
                    Sel::Field(k) => Sel::Field(k),
                    Sel::Elem(i) => Sel::Elem(self.save_int(&mut pre, i)),
                };
                let check = load(addr(copy_ptr(&base), copy_sel(&sel)), ty);
                self.discard(&mut pre, check);
                pre.extend(value.pre);
                match value.val {
                    Val::Never => return Frag::never(pre),
                    val => pre.push(Stm::Store(addr(base, sel), arg(val))),
                }
                pre
            }
            Place::Mem {
                mut pre, base, sel, ..
            } => {
                match value.val {
                    Val::Never => return Frag::never(pre),
                    val => pre.push(Stm::Store(addr(base, sel), arg(val))),
                }
                pre
            }
        };
        Frag {
            pre,
            val: Val::Unit,
        }
    }
}

/// A placeholder for an expression moved out of a value.
const NOTHING: Exp = Exp::Const(0);

fn stm(stms: Vec<Stm>) -> Stm {
    stms.into_iter()
        .rev()
        .reduce(|rest, s| Stm::Seq(Box::new(s), Box::new(rest)))
        .unwrap_or(Stm::Nop)
}

fn args(args: Vec<Arg>) -> Args {
    args.into_iter()
        .rev()
        .fold(Args::Nil, |rest, a| Args::Cons(a, Box::new(rest)))
}

fn bin(op: BinOp, a: Exp, b: Exp) -> Exp {
    Exp::BinOp(op, Box::new(a), Box::new(b))
}

fn int_op(op: Opcode, a: Exp, b: Exp) -> Exp {
    match op {
        Opcode::Add => bin(BinOp::Add, a, b),
        Opcode::Sub => bin(BinOp::Sub, a, b),
        Opcode::Mul => bin(BinOp::Mul, a, b),
        Opcode::Div => bin(BinOp::Div, a, b),
        Opcode::Eq => bin(BinOp::Eq, a, b),
        Opcode::Neq => bin(BinOp::Ne, a, b),
        Opcode::Lt => bin(BinOp::Lt, a, b),
        Opcode::Le => bin(BinOp::Le, a, b),
        Opcode::Gt => mk_gt(a, b),
        Opcode::Ge => mk_ge(a, b),
    }
}

/// The integer of a well-typed value.
fn int_exp(val: Val) -> Exp {
    match val {
        Val::Int(e) => e,
        _ => unreachable!("not an integer: {val:?}"),
    }
}

/// The pointer of a well-typed value.
fn ptr_exp(val: Val) -> PExp {
    match val {
        Val::Ptr(p, _) => p,
        Val::Nil => PExp::Nil,
        _ => unreachable!("not a pointer: {val:?}"),
    }
}

fn arg(val: Val) -> Arg {
    match val {
        Val::Int(e) => Arg::Int(e),
        val => Arg::Ptr(ptr_exp(val)),
    }
}

fn dst_access(d: Dst, ty: Ty) -> Access {
    match d {
        Dst::Int(t) => Access::Int(t),
        Dst::Ptr(t) => Access::Ptr(t, ty),
    }
}

fn dst_arg(d: Dst) -> Arg {
    match d {
        Dst::Int(t) => Arg::Int(Exp::Temp(t)),
        Dst::Ptr(t) => Arg::Ptr(PExp::Temp(t)),
    }
}

fn dst_val(d: Dst, ty: Ty) -> Val {
    match d {
        Dst::Int(t) => Val::Int(Exp::Temp(t)),
        Dst::Ptr(t) => Val::Ptr(PExp::Temp(t), ty),
    }
}

fn put(d: Dst, val: Val) -> Stm {
    match d {
        Dst::Int(t) => Stm::Move(t, int_exp(val)),
        Dst::Ptr(t) => Stm::PMove(t, ptr_exp(val)),
    }
}

fn addr(base: PExp, sel: Sel) -> Addr {
    match sel {
        Sel::Field(k) => Addr::Field(base, k),
        Sel::Elem(i) => Addr::Elem(base, i),
    }
}

fn load(a: Addr, ty: Ty) -> Val {
    match ty {
        Ty::Int => Val::Int(Exp::Load(Box::new(a))),
        _ => Val::Ptr(PExp::Load(Box::new(a)), ty),
    }
}

/// A copy of a saved pointer: a temporary or a constant.
fn copy_ptr(p: &PExp) -> PExp {
    match *p {
        PExp::Nil => PExp::Nil,
        PExp::Temp(t) => PExp::Temp(t),
        PExp::Str(k) => PExp::Str(k),
        PExp::Load(_) => unreachable!("a saved pointer"),
    }
}

fn copy_sel(sel: &Sel) -> Sel {
    match sel {
        Sel::Field(k) => Sel::Field(*k),
        Sel::Elem(Exp::Const(c)) => Sel::Elem(Exp::Const(*c)),
        Sel::Elem(Exp::Temp(t)) => Sel::Elem(Exp::Temp(*t)),
        Sel::Elem(_) => unreachable!("a saved index"),
    }
}
