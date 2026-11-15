//! The types of a program: the certificate (`Cert`) that lowering gives
//! beside the program, and its checker `check_shapes`.
//!
//! The IR has no types, but code generation needs them.  The section "Types"
//! of `README.md` gives the rules.

use crate::ir::*;
#[allow(unused_imports)] // used only in specifications and proofs
use alloc::boxed::Box;
use alloc::vec;
use alloc::vec::Vec;
use vstd::prelude::*;

verus! {

// ===== the certificate ===================================================

/// The type of a value, as code generation needs it.
#[derive(Clone, Copy, Debug)]
pub enum Ty {
    Int,
    Str,
    /// Record or array type `r` of the table of shapes.
    Ref(u32),
}

/// What the blocks of a record or array type hold.
#[derive(Debug)]
pub enum Shape {
    /// The types of the fields, in order.
    Record(Vec<Ty>),
    /// The type of the elements.
    Array(Ty),
}

/// The types of a function: of its parameters, in order, of its pointer
/// temporaries, indexed by temporary, and of its result.
#[derive(Debug)]
pub struct FunTys {
    pub params: Vec<Ty>,
    pub ptrs: Vec<Ty>,
    pub result: Ty,
}

/// The certificate of a program: its shapes, the types of each of its
/// functions, and the types of the pointer temporaries of its main
/// statement.
#[derive(Debug)]
pub struct Cert {
    pub shapes: Vec<Shape>,
    pub funs: Vec<FunTys>,
    pub main: Vec<Ty>,
}

// ===== well-typed expressions ============================================
//
// In what follows, `c` is the certificate, `n` the number of string
// literals of the program, and `g` the types of the pointer temporaries of
// the function the code belongs to.

pub open spec fn is_ptr(t: Ty) -> bool {
    !(t is Int)
}

/// The shape of a record or array type.
pub open spec fn shape_of(c: Cert, t: Ty) -> Option<Shape> {
    match t {
        Ty::Ref(r) => if (r as int) < c.shapes@.len() {
            Some(c.shapes@[r as int])
        } else {
            None
        },
        _ => None,
    }
}

/// `nil` has type `t`: a record type.
pub open spec fn nil_fits(c: Cert, t: Ty) -> bool {
    shape_of(c, t) matches Some(Shape::Record(_))
}

/// The type of field `k` of record type `t`.
pub open spec fn field_ty(c: Cert, t: Ty, k: u32) -> Option<Ty> {
    match shape_of(c, t) {
        Some(Shape::Record(fs)) => if (k as int) < fs@.len() {
            Some(fs@[k as int])
        } else {
            None
        },
        _ => None,
    }
}

/// The type of the elements of array type `t`.
pub open spec fn elem_ty(c: Cert, t: Ty) -> Option<Ty> {
    match shape_of(c, t) {
        Some(Shape::Array(e)) => Some(e),
        _ => None,
    }
}

/// The type of pointer temporary `x`.
pub open spec fn ptr_ty(g: Seq<Ty>, x: Temp) -> Option<Ty> {
    if (x as int) < g.len() && is_ptr(g[x as int]) {
        Some(g[x as int])
    } else {
        None
    }
}

/// Integer expression `e` is well-typed.
pub open spec fn exp_ok(e: Exp, c: Cert, n: nat, g: Seq<Ty>) -> bool
    decreases e,
{
    match e {
        Exp::Const(_) | Exp::Temp(_) => true,
        Exp::BinOp(_, a, b) => exp_ok(*a, c, n, g) && exp_ok(*b, c, n, g),
        Exp::Load(a) => addr_ty(*a, c, n, g) == Some(Ty::Int),
        // pointers of one record or array type, or `nil` and a record
        Exp::PtrEq(p, q) => match (pty(*p, c, n, g), pty(*q, c, n, g)) {
            (Some(t), Some(u)) => t == u && shape_of(c, t) is Some,
            (None, Some(u)) => *p == PExp::Nil && nil_fits(c, u),
            (Some(t), None) => *q == PExp::Nil && nil_fits(c, t),
            (None, None) => false,
        },
    }
}

/// The type of pointer expression `p`.  `nil` has none of its own: it has
/// every record type (`p_has`).
pub open spec fn pty(p: PExp, c: Cert, n: nat, g: Seq<Ty>) -> Option<Ty>
    decreases p,
{
    match p {
        PExp::Nil => None,
        PExp::Temp(x) => ptr_ty(g, x),
        PExp::Str(k) => if (k as int) < n {
            Some(Ty::Str)
        } else {
            None
        },
        PExp::Load(a) => match addr_ty(*a, c, n, g) {
            Some(t) => if is_ptr(t) {
                Some(t)
            } else {
                None
            },
            None => None,
        },
    }
}

/// The type of the word at `a`: a field of a record, or an element of an
/// array.
pub open spec fn addr_ty(a: Addr, c: Cert, n: nat, g: Seq<Ty>) -> Option<Ty>
    decreases a,
{
    match a {
        Addr::Field(p, k) => match pty(p, c, n, g) {
            Some(t) => field_ty(c, t, k),
            None => None,
        },
        Addr::Elem(p, i) => match pty(p, c, n, g) {
            Some(t) => if exp_ok(i, c, n, g) {
                elem_ty(c, t)
            } else {
                None
            },
            None => None,
        },
    }
}

/// Pointer expression `p` has type `t`.
pub open spec fn p_has(p: PExp, t: Ty, c: Cert, n: nat, g: Seq<Ty>) -> bool {
    match p {
        PExp::Nil => nil_fits(c, t),
        _ => pty(p, c, n, g) == Some(t),
    }
}

/// Expression `a`, of either sort, has type `t`.
pub open spec fn arg_has(a: Arg, t: Ty, c: Cert, n: nat, g: Seq<Ty>) -> bool {
    match a {
        Arg::Int(e) => t == Ty::Int && exp_ok(e, c, n, g),
        Arg::Ptr(p) => p_has(p, t, c, n, g),
    }
}

/// The arguments have the types `ts`, one each.
pub open spec fn args_have(
    a: Args,
    ts: Seq<Ty>,
    c: Cert,
    n: nat,
    g: Seq<Ty>,
) -> bool
    decreases a,
{
    match a {
        Args::Nil => ts.len() == 0,
        Args::Cons(x, r) => {
            &&& ts.len() > 0
            &&& arg_has(x, ts[0], c, n, g)
            &&& args_have(*r, ts.drop_first(), c, n, g)
        },
    }
}

// ===== well-typed statements =============================================

/// The type of temporary `d`.
pub open spec fn dst_ty(d: Dst, g: Seq<Ty>) -> Option<Ty> {
    match d {
        Dst::Int(_) => Some(Ty::Int),
        Dst::Ptr(x) => ptr_ty(g, x),
    }
}

/// `d`, if given, can take a result of type `r`.
pub open spec fn dst_has(d: Option<Dst>, r: Option<Ty>, g: Seq<Ty>) -> bool {
    match (d, r) {
        (None, _) => true,
        (Some(x), Some(t)) => dst_ty(x, g) == Some(t),
        (Some(_), None) => false,
    }
}

/// The type of a parameter or result of sort `s` of a `Sys` or `Lib`
/// function: every pointer they take or return is a string.
pub open spec fn str_ty(s: Sort) -> Ty {
    match s {
        Sort::Int => Ty::Int,
        Sort::Ptr => Ty::Str,
    }
}

pub open spec fn str_tys(ss: Seq<Sort>) -> Seq<Ty> {
    ss.map_values(|s: Sort| str_ty(s))
}

pub open spec fn rt_res_ty(f: Rt) -> Option<Ty> {
    match rt_result(f) {
        Some(s) => Some(str_ty(s)),
        None => None,
    }
}

/// `Alloc` function `k` can make a block of shape `sh` from `a`.
pub open spec fn alloc_ok(
    k: Alloc,
    sh: Option<Shape>,
    a: Args,
    c: Cert,
    n: nat,
    g: Seq<Ty>,
) -> bool {
    match (k, sh) {
        (Alloc::Record, Some(Shape::Record(fs))) => args_have(a, fs@, c, n, g),
        (Alloc::Array, Some(Shape::Array(e))) => {
            e == Ty::Int && args_have(a, seq![Ty::Int, e], c, n, g)
        },
        (Alloc::ArrayPtr, Some(Shape::Array(e))) => {
            is_ptr(e) && args_have(a, seq![Ty::Int, e], c, n, g)
        },
        _ => false,
    }
}

/// Runtime call `RtCall(d, f, a)` is well-typed.
pub open spec fn rt_ok(
    f: Rt,
    d: Option<Dst>,
    a: Args,
    c: Cert,
    n: nat,
    g: Seq<Ty>,
) -> bool {
    match f {
        // the new block has the type of the temporary it goes to
        Rt::Alloc(k) => match d {
            Some(Dst::Ptr(x)) => match ptr_ty(g, x) {
                Some(t) => alloc_ok(k, shape_of(c, t), a, c, n, g),
                None => false,
            },
            _ => false,
        },
        _ => {
            &&& args_have(a, str_tys(rt_params(f)), c, n, g)
            &&& dst_has(d, rt_res_ty(f), g)
        },
    }
}

/// Statement `s` is well-typed.
pub open spec fn stm_ok(s: Stm, c: Cert, n: nat, g: Seq<Ty>) -> bool
    decreases s,
{
    match s {
        Stm::Nop | Stm::Break(_) => true,
        Stm::Move(_, e) => exp_ok(e, c, n, g),
        Stm::PMove(x, p) => match ptr_ty(g, x) {
            Some(t) => p_has(p, t, c, n, g),
            None => false,
        },
        Stm::Store(a, v) => match addr_ty(a, c, n, g) {
            Some(t) => arg_has(v, t, c, n, g),
            None => false,
        },
        Stm::Seq(a, b) => stm_ok(*a, c, n, g) && stm_ok(*b, c, n, g),
        Stm::If(e, a, b) => {
            &&& exp_ok(e, c, n, g)
            &&& stm_ok(*a, c, n, g)
            &&& stm_ok(*b, c, n, g)
        },
        Stm::While(e, b) => exp_ok(e, c, n, g) && stm_ok(*b, c, n, g),
        Stm::Call(d, k, a) => {
            &&& (k as int) < c.funs@.len()
            &&& args_have(a, c.funs@[k as int].params@, c, n, g)
            &&& dst_has(d, Some(c.funs@[k as int].result), g)
        },
        Stm::RtCall(d, f, a) => rt_ok(f, d, a, c, n, g),
    }
}

/// Function `fun` has the types `ft`: its parameters have the types `ft`
/// gives them, and its body and result are well-typed.
pub open spec fn fun_ok(fun: Fun, ft: FunTys, c: Cert, n: nat) -> bool {
    let g = ft.ptrs@;
    &&& ft.params@.len() == fun.params@.len()
    &&& forall|i: int|
        0 <= i < fun.params@.len() ==> #[trigger] dst_ty(fun.params@[i], g)
            == Some(ft.params@[i])
    &&& stm_ok(fun.body, c, n, g)
    &&& arg_has(fun.result, ft.result, c, n, g)
}

/// Program `p` has the types `c`.
pub open spec fn shapes_ok(p: Prog, c: Cert) -> bool {
    let n = p.strs@.len();
    &&& c.funs@.len() == p.funs@.len()
    &&& stm_ok(p.main, c, n, c.main@)
    &&& forall|k: int|
        0 <= k < p.funs@.len() ==> #[trigger] fun_ok(
            p.funs@[k],
            c.funs@[k],
            c,
            n,
        )
}

// ===== the checker =======================================================

pub fn ty_eq(a: Ty, b: Ty) -> (r: bool)
    ensures
        r == (a == b),
{
    match (a, b) {
        (Ty::Int, Ty::Int) | (Ty::Str, Ty::Str) => true,
        (Ty::Ref(x), Ty::Ref(y)) => x == y,
        _ => false,
    }
}

fn is_ptr_of(t: Ty) -> (r: bool)
    ensures
        r == is_ptr(t),
{
    !matches!(t, Ty::Int)
}

fn is_nil(p: &PExp) -> (r: bool)
    ensures
        r == (*p == PExp::Nil),
{
    matches!(p, PExp::Nil)
}

/// `t` is a record or array type.
fn has_shape(c: &Cert, t: Ty) -> (r: bool)
    ensures
        r == shape_of(*c, t) is Some,
{
    match t {
        Ty::Ref(s) => (s as usize) < c.shapes.len(),
        _ => false,
    }
}

fn nil_fits_of(c: &Cert, t: Ty) -> (r: bool)
    ensures
        r == nil_fits(*c, t),
{
    let s = match t {
        Ty::Ref(s) => s,
        _ => return false,
    };
    if (s as usize) >= c.shapes.len() {
        return false;
    }
    match &c.shapes[s as usize] {
        Shape::Record(_) => true,
        Shape::Array(_) => false,
    }
}

fn field_ty_of(c: &Cert, t: Ty, k: u32) -> (r: Option<Ty>)
    ensures
        r == field_ty(*c, t, k),
{
    let s = match t {
        Ty::Ref(s) => s,
        _ => return None,
    };
    if (s as usize) >= c.shapes.len() {
        return None;
    }
    match &c.shapes[s as usize] {
        Shape::Record(fs) => if (k as usize) < fs.len() {
            Some(fs[k as usize])
        } else {
            None
        },
        Shape::Array(_) => None,
    }
}

fn elem_ty_of(c: &Cert, t: Ty) -> (r: Option<Ty>)
    ensures
        r == elem_ty(*c, t),
{
    let s = match t {
        Ty::Ref(s) => s,
        _ => return None,
    };
    if (s as usize) >= c.shapes.len() {
        return None;
    }
    match &c.shapes[s as usize] {
        Shape::Array(e) => Some(*e),
        Shape::Record(_) => None,
    }
}

fn ptr_ty_of(g: &[Ty], x: Temp) -> (r: Option<Ty>)
    ensures
        r == ptr_ty(g@, x),
{
    if (x as usize) < g.len() && is_ptr_of(g[x as usize]) {
        Some(g[x as usize])
    } else {
        None
    }
}

pub fn check_exp(e: &Exp, c: &Cert, n: usize, g: &Vec<Ty>) -> (r: bool)
    ensures
        r == exp_ok(*e, *c, n as nat, g@),
    decreases *e,
{
    match e {
        Exp::Const(_) | Exp::Temp(_) => true,
        Exp::BinOp(_, a, b) => check_exp(a, c, n, g) && check_exp(b, c, n, g),
        Exp::Load(a) => match addr_ty_of(a, c, n, g) {
            Some(t) => ty_eq(t, Ty::Int),
            None => false,
        },
        Exp::PtrEq(p, q) => {
            match (pty_of(p, c, n, g), pty_of(q, c, n, g)) {
                (Some(t), Some(u)) => ty_eq(t, u) && has_shape(c, t),
                (None, Some(u)) => is_nil(p) && nil_fits_of(c, u),
                (Some(t), None) => is_nil(q) && nil_fits_of(c, t),
                (None, None) => false,
            }
        },
    }
}

#[allow(clippy::manual_filter)] // vstd has no spec of `Option::filter`
pub fn pty_of(p: &PExp, c: &Cert, n: usize, g: &Vec<Ty>) -> (r: Option<Ty>)
    ensures
        r == pty(*p, *c, n as nat, g@),
    decreases *p,
{
    match p {
        PExp::Nil => None,
        PExp::Temp(x) => ptr_ty_of(g, *x),
        PExp::Str(k) => if (*k as usize) < n {
            Some(Ty::Str)
        } else {
            None
        },
        PExp::Load(a) => match addr_ty_of(a, c, n, g) {
            Some(t) => if is_ptr_of(t) {
                Some(t)
            } else {
                None
            },
            None => None,
        },
    }
}

pub fn addr_ty_of(
    a: &Addr,
    c: &Cert,
    n: usize,
    g: &Vec<Ty>,
) -> (r: Option<Ty>)
    ensures
        r == addr_ty(*a, *c, n as nat, g@),
    decreases *a,
{
    match a {
        Addr::Field(p, k) => match pty_of(p, c, n, g) {
            Some(t) => field_ty_of(c, t, *k),
            None => None,
        },
        Addr::Elem(p, i) => match pty_of(p, c, n, g) {
            Some(t) => if check_exp(i, c, n, g) {
                elem_ty_of(c, t)
            } else {
                None
            },
            None => None,
        },
    }
}

fn p_has_of(p: &PExp, t: Ty, c: &Cert, n: usize, g: &Vec<Ty>) -> (r: bool)
    ensures
        r == p_has(*p, t, *c, n as nat, g@),
{
    match p {
        PExp::Nil => nil_fits_of(c, t),
        _ => match pty_of(p, c, n, g) {
            Some(u) => ty_eq(u, t),
            None => false,
        },
    }
}

fn check_arg(a: &Arg, t: Ty, c: &Cert, n: usize, g: &Vec<Ty>) -> (r: bool)
    ensures
        r == arg_has(*a, t, *c, n as nat, g@),
{
    match a {
        Arg::Int(e) => ty_eq(t, Ty::Int) && check_exp(e, c, n, g),
        Arg::Ptr(p) => p_has_of(p, t, c, n, g),
    }
}

/// The arguments `a` have the types `ts[i..]`.
fn args_have_of(
    a: &Args,
    ts: &Vec<Ty>,
    i: usize,
    c: &Cert,
    n: usize,
    g: &Vec<Ty>,
) -> (r: bool)
    requires
        i <= ts@.len(),
    ensures
        r == args_have(
            *a,
            ts@.subrange(i as int, ts@.len() as int),
            *c,
            n as nat,
            g@,
        ),
    decreases *a,
{
    let ghost rest = ts@.subrange(i as int, ts@.len() as int);
    match a {
        Args::Nil => i == ts.len(),
        Args::Cons(x, more) => {
            if i == ts.len() {
                return false;
            }
            let head = check_arg(x, ts[i], c, n, g);
            let tail = args_have_of(more, ts, i + 1, c, n, g);
            proof {
                // the rest of the types after the first
                assert(rest[0] == ts@[i as int]);
                assert(rest.drop_first() =~= ts@.subrange(
                    i + 1,
                    ts@.len() as int,
                ));
            }
            head && tail
        },
    }
}

/// The arguments `a` have the types `ts`.
fn args_have_all(
    a: &Args,
    ts: &Vec<Ty>,
    c: &Cert,
    n: usize,
    g: &Vec<Ty>,
) -> (r: bool)
    ensures
        r == args_have(*a, ts@, *c, n as nat, g@),
{
    proof {
        assert(ts@.subrange(0, ts@.len() as int) =~= ts@);
    }
    args_have_of(a, ts, 0, c, n, g)
}

fn dst_ty_of(d: Dst, g: &[Ty]) -> (r: Option<Ty>)
    ensures
        r == dst_ty(d, g@),
{
    match d {
        Dst::Int(_) => Some(Ty::Int),
        Dst::Ptr(x) => ptr_ty_of(g, x),
    }
}

fn dst_has_of(d: Option<Dst>, r: Option<Ty>, g: &[Ty]) -> (b: bool)
    ensures
        b == dst_has(d, r, g@),
{
    match (d, r) {
        (None, _) => true,
        (Some(x), Some(t)) => match dst_ty_of(x, g) {
            Some(u) => ty_eq(u, t),
            None => false,
        },
        (Some(_), None) => false,
    }
}

fn str_ty_of(s: Sort) -> (r: Ty)
    ensures
        r == str_ty(s),
{
    match s {
        Sort::Int => Ty::Int,
        Sort::Ptr => Ty::Str,
    }
}

fn rt_tys_of(f: Rt) -> (r: Vec<Ty>)
    ensures
        r@ == str_tys(rt_params(f)),
{
    let ss = rt_params_of(f);
    let mut r: Vec<Ty> = Vec::new();
    let mut i: usize = 0;
    while i < ss.len()
        invariant
            ss@ == rt_params(f),
            i <= ss@.len(),
            r@ == str_tys(ss@.subrange(0, i as int)),
        decreases ss@.len() - i,
    {
        r.push(str_ty_of(ss[i]));
        proof {
            assert(str_tys(ss@.subrange(0, i + 1)) =~= str_tys(
                ss@.subrange(0, i as int),
            ).push(str_ty(ss@[i as int])));
        }
        i += 1;
    }
    proof {
        assert(ss@.subrange(0, ss@.len() as int) =~= ss@);
    }
    r
}

fn rt_res_ty_of(f: Rt) -> (r: Option<Ty>)
    ensures
        r == rt_res_ty(f),
{
    rt_result_of(f).map(str_ty_of)
}

fn check_alloc(
    k: Alloc,
    d: Option<Dst>,
    a: &Args,
    c: &Cert,
    n: usize,
    g: &Vec<Ty>,
) -> (r: bool)
    ensures
        r == rt_ok(Rt::Alloc(k), d, *a, *c, n as nat, g@),
{
    let x = match d {
        Some(Dst::Ptr(x)) => x,
        _ => return false,
    };
    let s = match ptr_ty_of(g, x) {
        Some(Ty::Ref(s)) => s,
        _ => return false,
    };
    if (s as usize) >= c.shapes.len() {
        return false;
    }
    match &c.shapes[s as usize] {
        Shape::Record(fs) => match k {
            Alloc::Record => args_have_all(a, fs, c, n, g),
            _ => false,
        },
        Shape::Array(e) => {
            let e = *e;
            let fits = match k {
                Alloc::Record => false,
                Alloc::Array => ty_eq(e, Ty::Int),
                Alloc::ArrayPtr => is_ptr_of(e),
            };
            if !fits {
                return false;
            }
            // a length, and an initial value
            let ts: Vec<Ty> = vec![Ty::Int, e];
            proof {
                assert(ts@ =~= seq![Ty::Int, e]);
            }
            args_have_all(a, &ts, c, n, g)
        },
    }
}

fn check_rt(
    f: Rt,
    d: Option<Dst>,
    a: &Args,
    c: &Cert,
    n: usize,
    g: &Vec<Ty>,
) -> (r: bool)
    ensures
        r == rt_ok(f, d, *a, *c, n as nat, g@),
{
    match f {
        Rt::Alloc(k) => check_alloc(k, d, a, c, n, g),
        _ => {
            let ts = rt_tys_of(f);
            args_have_all(a, &ts, c, n, g) && dst_has_of(d, rt_res_ty_of(f), g)
        },
    }
}

pub fn check_stm(s: &Stm, c: &Cert, n: usize, g: &Vec<Ty>) -> (r: bool)
    ensures
        r == stm_ok(*s, *c, n as nat, g@),
    decreases *s,
{
    match s {
        Stm::Nop | Stm::Break(_) => true,
        Stm::Move(_, e) => check_exp(e, c, n, g),
        Stm::PMove(x, p) => match ptr_ty_of(g, *x) {
            Some(t) => p_has_of(p, t, c, n, g),
            None => false,
        },
        Stm::Store(a, v) => match addr_ty_of(a, c, n, g) {
            Some(t) => check_arg(v, t, c, n, g),
            None => false,
        },
        Stm::Seq(a, b) => check_stm(a, c, n, g) && check_stm(b, c, n, g),
        Stm::If(e, a, b) => {
            check_exp(e, c, n, g) && check_stm(a, c, n, g)
                && check_stm(b, c, n, g)
        },
        Stm::While(e, b) => check_exp(e, c, n, g) && check_stm(b, c, n, g),
        Stm::Call(d, k, a) => {
            if (*k as usize) >= c.funs.len() {
                return false;
            }
            let ft = &c.funs[*k as usize];
            args_have_all(a, &ft.params, c, n, g)
                && dst_has_of(*d, Some(ft.result), g)
        },
        Stm::RtCall(d, f, a) => check_rt(*f, *d, a, c, n, g),
    }
}

fn check_fun(fun: &Fun, ft: &FunTys, c: &Cert, n: usize) -> (r: bool)
    ensures
        r == fun_ok(*fun, *ft, *c, n as nat),
{
    let g = &ft.ptrs;
    if ft.params.len() != fun.params.len() {
        return false;
    }
    let mut i: usize = 0;
    while i < fun.params.len()
        invariant
            g@ == ft.ptrs@,
            ft.params@.len() == fun.params@.len(),
            i <= fun.params@.len(),
            forall|j: int|
                0 <= j < i ==> #[trigger] dst_ty(fun.params@[j], g@)
                    == Some(ft.params@[j]),
        decreases fun.params@.len() - i,
    {
        let fits = match dst_ty_of(fun.params[i], g) {
            Some(u) => ty_eq(u, ft.params[i]),
            None => false,
        };
        if !fits {
            proof {
                // parameter `i` is the witness
                assert(dst_ty(fun.params@[i as int], g@) != Some(
                    ft.params@[i as int],
                ));
            }
            return false;
        }
        i += 1;
    }
    check_stm(&fun.body, c, n, g) && check_arg(&fun.result, ft.result, c, n, g)
}

/// Check a program against its certificate.
pub fn check_shapes(p: &Prog, c: &Cert) -> (r: bool)
    ensures
        r == shapes_ok(*p, *c),
{
    let n = p.strs.len();
    if c.funs.len() != p.funs.len() || !check_stm(&p.main, c, n, &c.main) {
        return false;
    }
    let mut k: usize = 0;
    while k < p.funs.len()
        invariant
            n == p.strs@.len(),
            c.funs@.len() == p.funs@.len(),
            stm_ok(p.main, *c, n as nat, c.main@),
            k <= p.funs@.len(),
            forall|j: int|
                0 <= j < k ==> #[trigger] fun_ok(
                    p.funs@[j],
                    c.funs@[j],
                    *c,
                    n as nat,
                ),
        decreases p.funs@.len() - k,
    {
        if !check_fun(&p.funs[k], &c.funs[k], c, n) {
            proof {
                // function `k` is the witness
                let (fun, ft) = (p.funs@[k as int], c.funs@[k as int]);
                assert(!fun_ok(fun, ft, *c, n as nat));
            }
            return false;
        }
        k += 1;
    }
    true
}

// ===== passes keep the types =============================================
//
// As `wf::keeps_wf` for well-formedness: `keeps_shapes(s, r)` says that `r`
// is well-typed wherever `s` is, under every certificate, so a pass that
// keeps it turns a well-typed program into a well-typed one.  The passes
// rewrite expressions too, so expressions, addresses and arguments have
// such relations of their own.

/// `r` is well-typed wherever `e` is.
pub open spec fn keeps_exp(e: Exp, r: Exp) -> bool {
    forall|c: Cert, n: nat, g: Seq<Ty>|
        exp_ok(e, c, n, g) ==> #[trigger] exp_ok(r, c, n, g)
}

/// `r` is `nil` exactly when `p` is, and has the type of `p` wherever `p`
/// has one.
pub open spec fn keeps_pexp(p: PExp, r: PExp) -> bool {
    &&& (r == PExp::Nil) == (p == PExp::Nil)
    &&& forall|c: Cert, n: nat, g: Seq<Ty>|
        pty(p, c, n, g) is Some ==> #[trigger] pty(r, c, n, g) == pty(
            p,
            c,
            n,
            g,
        )
}

/// `r` has the type of `a` wherever `a` has one.
pub open spec fn keeps_addr(a: Addr, r: Addr) -> bool {
    forall|c: Cert, n: nat, g: Seq<Ty>|
        addr_ty(a, c, n, g) is Some ==> #[trigger] addr_ty(r, c, n, g)
            == addr_ty(a, c, n, g)
}

pub open spec fn keeps_arg(a: Arg, r: Arg) -> bool {
    forall|c: Cert, n: nat, g: Seq<Ty>, t: Ty|
        arg_has(a, t, c, n, g) ==> #[trigger] arg_has(r, t, c, n, g)
}

pub open spec fn keeps_args(a: Args, r: Args) -> bool {
    forall|c: Cert, n: nat, g: Seq<Ty>, ts: Seq<Ty>|
        args_have(a, ts, c, n, g) ==> #[trigger] args_have(r, ts, c, n, g)
}

/// `r` is well-typed wherever `s` is.
pub open spec fn keeps_shapes(s: Stm, r: Stm) -> bool {
    forall|c: Cert, n: nat, g: Seq<Ty>|
        stm_ok(s, c, n, g) ==> #[trigger] stm_ok(r, c, n, g)
}

// ----- expressions -------------------------------------------------------

pub proof fn lemma_keeps_exp_refl(e: Exp)
    ensures
        keeps_exp(e, e),
{
}

pub proof fn lemma_keeps_exp_trans(a: Exp, b: Exp, d: Exp)
    requires
        keeps_exp(a, b),
        keeps_exp(b, d),
    ensures
        keeps_exp(a, d),
{
    assert forall|c: Cert, n: nat, g: Seq<Ty>|
        exp_ok(a, c, n, g) implies #[trigger] exp_ok(d, c, n, g) by {
        assert(exp_ok(b, c, n, g));
    }
}

/// A constant is well-typed anywhere.
pub proof fn lemma_keeps_exp_const(e: Exp, v: i64)
    ensures
        keeps_exp(e, Exp::Const(v)),
{
}

/// Either operand of a well-typed operation is well-typed.
pub proof fn lemma_keeps_exp_operands(op: BinOp, a: Exp, b: Exp)
    ensures
        keeps_exp(mk_bin(op, a, b), a),
        keeps_exp(mk_bin(op, a, b), b),
{
}

/// `(x + c1) + c2` and `x + c` are well-typed together.
pub proof fn lemma_keeps_exp_reassoc(x: Exp, c1: i64, c2: i64, k: i64)
    ensures
        keeps_exp(
            mk_bin(
                BinOp::Add,
                mk_bin(BinOp::Add, x, Exp::Const(c1)),
                Exp::Const(c2),
            ),
            mk_bin(BinOp::Add, x, Exp::Const(k)),
        ),
{
    let inner = mk_bin(BinOp::Add, x, Exp::Const(c1));
    let r = mk_bin(BinOp::Add, x, Exp::Const(k));
    assert forall|c: Cert, n: nat, g: Seq<Ty>|
        exp_ok(mk_bin(BinOp::Add, inner, Exp::Const(c2)), c, n, g)
            implies #[trigger] exp_ok(r, c, n, g) by {
        // { x is well-typed, as part of x + c1, and so is the constant }
        assert(exp_ok(inner, c, n, g));
        assert(exp_ok(Exp::Const(k), c, n, g));
    }
}

pub proof fn lemma_keeps_exp_bin(op: BinOp, a: Exp, a2: Exp, b: Exp, b2: Exp)
    requires
        keeps_exp(a, a2),
        keeps_exp(b, b2),
    ensures
        keeps_exp(mk_bin(op, a, b), mk_bin(op, a2, b2)),
{
    assert forall|c: Cert, n: nat, g: Seq<Ty>|
        exp_ok(mk_bin(op, a, b), c, n, g) implies #[trigger] exp_ok(
        mk_bin(op, a2, b2),
        c,
        n,
        g,
    ) by {
        assert(exp_ok(a2, c, n, g) && exp_ok(b2, c, n, g));
    }
}

pub proof fn lemma_keeps_exp_load(a: Addr, a2: Addr)
    requires
        keeps_addr(a, a2),
    ensures
        keeps_exp(Exp::Load(Box::new(a)), Exp::Load(Box::new(a2))),
{
    assert forall|c: Cert, n: nat, g: Seq<Ty>|
        exp_ok(Exp::Load(Box::new(a)), c, n, g) implies #[trigger] exp_ok(
        Exp::Load(Box::new(a2)),
        c,
        n,
        g,
    ) by {
        assert(addr_ty(a2, c, n, g) == addr_ty(a, c, n, g));
    }
}

pub proof fn lemma_keeps_exp_ptr_eq(p: PExp, p2: PExp, q: PExp, q2: PExp)
    requires
        keeps_pexp(p, p2),
        keeps_pexp(q, q2),
    ensures
        keeps_exp(
            Exp::PtrEq(Box::new(p), Box::new(q)),
            Exp::PtrEq(Box::new(p2), Box::new(q2)),
        ),
{
    let e = Exp::PtrEq(Box::new(p), Box::new(q));
    let r = Exp::PtrEq(Box::new(p2), Box::new(q2));
    assert forall|c: Cert, n: nat, g: Seq<Ty>|
        exp_ok(e, c, n, g) implies #[trigger] exp_ok(r, c, n, g) by {
        // { the same types, and nil where there was nil }
        if pty(p, c, n, g) is Some {
            assert(pty(p2, c, n, g) == pty(p, c, n, g));
        }
        if pty(q, c, n, g) is Some {
            assert(pty(q2, c, n, g) == pty(q, c, n, g));
        }
    }
}

pub proof fn lemma_keeps_pexp_refl(p: PExp)
    ensures
        keeps_pexp(p, p),
{
}

pub proof fn lemma_keeps_pexp_load(a: Addr, a2: Addr)
    requires
        keeps_addr(a, a2),
    ensures
        keeps_pexp(PExp::Load(Box::new(a)), PExp::Load(Box::new(a2))),
{
    let p = PExp::Load(Box::new(a));
    let r = PExp::Load(Box::new(a2));
    assert forall|c: Cert, n: nat, g: Seq<Ty>|
        pty(p, c, n, g) is Some implies #[trigger] pty(r, c, n, g) == pty(
        p,
        c,
        n,
        g,
    ) by {
        assert(addr_ty(a2, c, n, g) == addr_ty(a, c, n, g));
    }
}

pub proof fn lemma_keeps_addr_field(p: PExp, p2: PExp, k: u32)
    requires
        keeps_pexp(p, p2),
    ensures
        keeps_addr(Addr::Field(p, k), Addr::Field(p2, k)),
{
    assert forall|c: Cert, n: nat, g: Seq<Ty>|
        addr_ty(Addr::Field(p, k), c, n, g) is Some implies #[trigger] addr_ty(
        Addr::Field(p2, k),
        c,
        n,
        g,
    ) == addr_ty(Addr::Field(p, k), c, n, g) by {
        assert(pty(p2, c, n, g) == pty(p, c, n, g));
    }
}

pub proof fn lemma_keeps_addr_elem(p: PExp, p2: PExp, i: Exp, i2: Exp)
    requires
        keeps_pexp(p, p2),
        keeps_exp(i, i2),
    ensures
        keeps_addr(Addr::Elem(p, i), Addr::Elem(p2, i2)),
{
    assert forall|c: Cert, n: nat, g: Seq<Ty>|
        addr_ty(Addr::Elem(p, i), c, n, g) is Some implies #[trigger] addr_ty(
        Addr::Elem(p2, i2),
        c,
        n,
        g,
    ) == addr_ty(Addr::Elem(p, i), c, n, g) by {
        assert(pty(p2, c, n, g) == pty(p, c, n, g));
        assert(exp_ok(i2, c, n, g));
    }
}

pub proof fn lemma_keeps_arg_int(e: Exp, e2: Exp)
    requires
        keeps_exp(e, e2),
    ensures
        keeps_arg(Arg::Int(e), Arg::Int(e2)),
{
    assert forall|c: Cert, n: nat, g: Seq<Ty>, t: Ty|
        arg_has(Arg::Int(e), t, c, n, g) implies #[trigger] arg_has(
        Arg::Int(e2),
        t,
        c,
        n,
        g,
    ) by {
        assert(exp_ok(e2, c, n, g));
    }
}

pub proof fn lemma_keeps_arg_ptr(p: PExp, p2: PExp)
    requires
        keeps_pexp(p, p2),
    ensures
        keeps_arg(Arg::Ptr(p), Arg::Ptr(p2)),
{
    assert forall|c: Cert, n: nat, g: Seq<Ty>, t: Ty|
        arg_has(Arg::Ptr(p), t, c, n, g) implies #[trigger] arg_has(
        Arg::Ptr(p2),
        t,
        c,
        n,
        g,
    ) by {
        if p != PExp::Nil {
            assert(pty(p2, c, n, g) == pty(p, c, n, g));
        }
    }
}

pub proof fn lemma_keeps_args_refl(a: Args)
    ensures
        keeps_args(a, a),
{
}

pub proof fn lemma_keeps_args_cons(x: Arg, x2: Arg, r: Args, r2: Args)
    requires
        keeps_arg(x, x2),
        keeps_args(r, r2),
    ensures
        keeps_args(Args::Cons(x, Box::new(r)), Args::Cons(x2, Box::new(r2))),
{
    let a = Args::Cons(x, Box::new(r));
    let a2 = Args::Cons(x2, Box::new(r2));
    assert forall|c: Cert, n: nat, g: Seq<Ty>, ts: Seq<Ty>|
        args_have(a, ts, c, n, g) implies #[trigger] args_have(
        a2,
        ts,
        c,
        n,
        g,
    ) by {
        // { the first argument, then the rest }
        assert(arg_has(x2, ts[0], c, n, g));
        assert(args_have(r2, ts.drop_first(), c, n, g));
    }
}

// ----- statements --------------------------------------------------------

pub proof fn lemma_keeps_shapes_refl(s: Stm)
    ensures
        keeps_shapes(s, s),
{
}

pub proof fn lemma_keeps_shapes_trans(s: Stm, q: Stm, r: Stm)
    requires
        keeps_shapes(s, q),
        keeps_shapes(q, r),
    ensures
        keeps_shapes(s, r),
{
    assert forall|c: Cert, n: nat, g: Seq<Ty>|
        stm_ok(s, c, n, g) implies #[trigger] stm_ok(r, c, n, g) by {
        assert(stm_ok(q, c, n, g));
    }
}

/// `Nop` can replace anything.
pub proof fn lemma_keeps_shapes_nop(s: Stm)
    ensures
        keeps_shapes(s, Stm::Nop),
{
}

pub proof fn lemma_keeps_shapes_seq(a: Stm, a2: Stm, b: Stm, b2: Stm)
    requires
        keeps_shapes(a, a2),
        keeps_shapes(b, b2),
    ensures
        keeps_shapes(
            Stm::Seq(Box::new(a), Box::new(b)),
            Stm::Seq(Box::new(a2), Box::new(b2)),
        ),
{
    let s = Stm::Seq(Box::new(a), Box::new(b));
    let r = Stm::Seq(Box::new(a2), Box::new(b2));
    assert forall|c: Cert, n: nat, g: Seq<Ty>|
        stm_ok(s, c, n, g) implies #[trigger] stm_ok(r, c, n, g) by {
        assert(stm_ok(a2, c, n, g) && stm_ok(b2, c, n, g));
    }
}

/// Either part of a sequence can replace it.
pub proof fn lemma_keeps_shapes_seq_part(a: Stm, b: Stm)
    ensures
        keeps_shapes(Stm::Seq(Box::new(a), Box::new(b)), a),
        keeps_shapes(Stm::Seq(Box::new(a), Box::new(b)), b),
{
}

pub proof fn lemma_keeps_shapes_if(
    e: Exp,
    e2: Exp,
    a: Stm,
    a2: Stm,
    b: Stm,
    b2: Stm,
)
    requires
        keeps_exp(e, e2),
        keeps_shapes(a, a2),
        keeps_shapes(b, b2),
    ensures
        keeps_shapes(
            Stm::If(e, Box::new(a), Box::new(b)),
            Stm::If(e2, Box::new(a2), Box::new(b2)),
        ),
{
    let s = Stm::If(e, Box::new(a), Box::new(b));
    let r = Stm::If(e2, Box::new(a2), Box::new(b2));
    assert forall|c: Cert, n: nat, g: Seq<Ty>|
        stm_ok(s, c, n, g) implies #[trigger] stm_ok(r, c, n, g) by {
        assert(exp_ok(e2, c, n, g));
        assert(stm_ok(a2, c, n, g) && stm_ok(b2, c, n, g));
    }
}

/// Either branch can replace an `If`.
pub proof fn lemma_keeps_shapes_if_branch(e: Exp, a: Stm, b: Stm)
    ensures
        keeps_shapes(Stm::If(e, Box::new(a), Box::new(b)), a),
        keeps_shapes(Stm::If(e, Box::new(a), Box::new(b)), b),
{
}

pub proof fn lemma_keeps_shapes_while(e: Exp, e2: Exp, b: Stm, b2: Stm)
    requires
        keeps_exp(e, e2),
        keeps_shapes(b, b2),
    ensures
        keeps_shapes(
            Stm::While(e, Box::new(b)),
            Stm::While(e2, Box::new(b2)),
        ),
{
    let s = Stm::While(e, Box::new(b));
    let r = Stm::While(e2, Box::new(b2));
    assert forall|c: Cert, n: nat, g: Seq<Ty>|
        stm_ok(s, c, n, g) implies #[trigger] stm_ok(r, c, n, g) by {
        assert(exp_ok(e2, c, n, g) && stm_ok(b2, c, n, g));
    }
}

pub proof fn lemma_keeps_shapes_move(t: Temp, e: Exp, e2: Exp)
    requires
        keeps_exp(e, e2),
    ensures
        keeps_shapes(Stm::Move(t, e), Stm::Move(t, e2)),
{
    assert forall|c: Cert, n: nat, g: Seq<Ty>|
        stm_ok(Stm::Move(t, e), c, n, g) implies #[trigger] stm_ok(
        Stm::Move(t, e2),
        c,
        n,
        g,
    ) by {
        assert(exp_ok(e2, c, n, g));
    }
}

pub proof fn lemma_keeps_shapes_pmove(x: Temp, p: PExp, p2: PExp)
    requires
        keeps_pexp(p, p2),
    ensures
        keeps_shapes(Stm::PMove(x, p), Stm::PMove(x, p2)),
{
    assert forall|c: Cert, n: nat, g: Seq<Ty>|
        stm_ok(Stm::PMove(x, p), c, n, g) implies #[trigger] stm_ok(
        Stm::PMove(x, p2),
        c,
        n,
        g,
    ) by {
        if p != PExp::Nil {
            assert(pty(p2, c, n, g) == pty(p, c, n, g));
        }
    }
}

pub proof fn lemma_keeps_shapes_store(a: Addr, a2: Addr, v: Arg, v2: Arg)
    requires
        keeps_addr(a, a2),
        keeps_arg(v, v2),
    ensures
        keeps_shapes(Stm::Store(a, v), Stm::Store(a2, v2)),
{
    assert forall|c: Cert, n: nat, g: Seq<Ty>|
        stm_ok(Stm::Store(a, v), c, n, g) implies #[trigger] stm_ok(
        Stm::Store(a2, v2),
        c,
        n,
        g,
    ) by {
        // { the place has its type, and the value too }
        let t = addr_ty(a, c, n, g)->Some_0;
        assert(addr_ty(a2, c, n, g) == Some(t));
        assert(arg_has(v2, t, c, n, g));
    }
}

pub proof fn lemma_keeps_shapes_call(
    d: Option<Dst>,
    k: FunId,
    a: Args,
    a2: Args,
)
    requires
        keeps_args(a, a2),
    ensures
        keeps_shapes(Stm::Call(d, k, a), Stm::Call(d, k, a2)),
{
    assert forall|c: Cert, n: nat, g: Seq<Ty>|
        stm_ok(Stm::Call(d, k, a), c, n, g) implies #[trigger] stm_ok(
        Stm::Call(d, k, a2),
        c,
        n,
        g,
    ) by {
        assert(args_have(a2, c.funs@[k as int].params@, c, n, g));
    }
}

pub proof fn lemma_keeps_shapes_rtcall(d: Option<Dst>, f: Rt, a: Args, a2: Args)
    requires
        keeps_args(a, a2),
    ensures
        keeps_shapes(Stm::RtCall(d, f, a), Stm::RtCall(d, f, a2)),
{
    assert forall|c: Cert, n: nat, g: Seq<Ty>|
        stm_ok(Stm::RtCall(d, f, a), c, n, g) implies #[trigger] stm_ok(
        Stm::RtCall(d, f, a2),
        c,
        n,
        g,
    ) by {
        // { the arguments keep whichever types the call needs }
        let ts = str_tys(rt_params(f));
        assert(args_have(a, ts, c, n, g) ==> args_have(a2, ts, c, n, g));
        if let Some(Dst::Ptr(x)) = d {
            if let Some(t) = ptr_ty(g, x) {
                match shape_of(c, t) {
                    Some(Shape::Record(fs)) => {
                        assert(args_have(a, fs@, c, n, g) ==> args_have(
                            a2,
                            fs@,
                            c,
                            n,
                            g,
                        ));
                    },
                    Some(Shape::Array(e)) => {
                        let ts2 = seq![Ty::Int, e];
                        assert(args_have(a, ts2, c, n, g) ==> args_have(
                            a2,
                            ts2,
                            c,
                            n,
                            g,
                        ));
                    },
                    None => {},
                }
            }
        }
    }
}

/// A program whose main statement, function bodies and results keep the
/// types of the old ones, with the same parameters and string literals,
/// is well-typed wherever the old one is.
pub proof fn lemma_keeps_shapes_prog(p: Prog, q: Prog)
    requires
        q.strs@.len() == p.strs@.len(),
        q.funs@.len() == p.funs@.len(),
        keeps_shapes(p.main, q.main),
        forall|k: int|
            0 <= k < p.funs@.len() ==> #[trigger] q.funs@[k].params@
                == p.funs@[k].params@,
        forall|k: int|
            0 <= k < p.funs@.len() ==> #[trigger] keeps_shapes(
                p.funs@[k].body,
                q.funs@[k].body,
            ),
        forall|k: int|
            0 <= k < p.funs@.len() ==> #[trigger] keeps_arg(
                p.funs@[k].result,
                q.funs@[k].result,
            ),
    ensures
        forall|c: Cert| shapes_ok(p, c) ==> #[trigger] shapes_ok(q, c),
{
    assert forall|c: Cert| shapes_ok(p, c) implies #[trigger] shapes_ok(
        q,
        c,
    ) by {
        let n = p.strs@.len();
        assert(stm_ok(q.main, c, n, c.main@));
        assert forall|k: int| 0 <= k < q.funs@.len() implies #[trigger] fun_ok(
            q.funs@[k],
            c.funs@[k],
            c,
            n,
        ) by {
            // { the same parameters; a body and a result that keep the types }
            let (f, f2, ft) = (p.funs@[k], q.funs@[k], c.funs@[k]);
            assert(fun_ok(f, ft, c, n));
            assert(f2.params@ == f.params@);
            assert(keeps_shapes(f.body, f2.body));
            assert(stm_ok(f2.body, c, n, ft.ptrs@));
            assert(keeps_arg(f.result, f2.result));
            assert(arg_has(f2.result, ft.result, c, n, ft.ptrs@));
        }
    }
}

} // verus!
