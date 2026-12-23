// SPDX-License-Identifier: LicenseRef-MITNC-1.0

//! Executable checks of `check_shapes` against the rules of the type checker:
//! programs as lowering gives them, and programs that break one rule each.

use tiger_opt::ir::{
    args_of, Addr, Alloc, Arg, BinOp, Dst, Exp, Fun, Lib, PExp, Prog, Rt, Stm,
    Sys,
};
use tiger_opt::pipeline::Pass;
use tiger_opt::prog::optimize_prog;
use tiger_opt::sem::{Mode, Overflow, Width};
use tiger_opt::shape::{check_shapes, Cert, FunTys, Shape, Ty};
use tiger_opt::tiger::{mk_gt, mk_ptr_ne};

// ----- constructors --------------------------------------------------------

fn c(v: i64) -> Exp {
    Exp::Const(v)
}
fn t(n: u32) -> Exp {
    Exp::Temp(n)
}
fn pt(n: u32) -> PExp {
    PExp::Temp(n)
}
fn nil() -> PExp {
    PExp::Nil
}
fn field(p: PExp, k: u32) -> Addr {
    Addr::Field(p, k)
}
fn elem(p: PExp, i: Exp) -> Addr {
    Addr::Elem(p, i)
}
fn load(a: Addr) -> Exp {
    Exp::Load(Box::new(a))
}
fn pload(a: Addr) -> PExp {
    PExp::Load(Box::new(a))
}
fn ptr_eq(p: PExp, q: PExp) -> Exp {
    Exp::PtrEq(Box::new(p), Box::new(q))
}
fn int(e: Exp) -> Arg {
    Arg::Int(e)
}
fn ptr(p: PExp) -> Arg {
    Arg::Ptr(p)
}
fn lit(k: u32) -> Arg {
    ptr(PExp::Str(k))
}
fn mv(n: u32, e: Exp) -> Stm {
    Stm::Move(n, e)
}
fn pmv(n: u32, p: PExp) -> Stm {
    Stm::PMove(n, p)
}
fn store(a: Addr, v: Arg) -> Stm {
    Stm::Store(a, v)
}
fn rt(d: Option<Dst>, f: Rt, a: Vec<Arg>) -> Stm {
    Stm::RtCall(d, f, args_of(a))
}
fn call(d: Option<Dst>, k: u32, a: Vec<Arg>) -> Stm {
    Stm::Call(d, k, args_of(a))
}
fn into(n: u32) -> Option<Dst> {
    Some(Dst::Int(n))
}
fn into_ptr(n: u32) -> Option<Dst> {
    Some(Dst::Ptr(n))
}
/// The statements in order.
fn block(ss: Vec<Stm>) -> Stm {
    ss.into_iter()
        .reduce(|a, b| Stm::Seq(Box::new(a), Box::new(b)))
        .unwrap_or(Stm::Nop)
}

fn record(fs: Vec<Ty>) -> Shape {
    Shape::Record(fs)
}
fn array(e: Ty) -> Shape {
    Shape::Array(e)
}
/// A record into pointer temporary `x`, from the values `a`.
fn new_record(x: u32, a: Vec<Arg>) -> Stm {
    rt(into_ptr(x), Rt::Alloc(Alloc::Record), a)
}
/// An array of `n` copies of `v` into pointer temporary `x`.
fn new_array(x: u32, n: i64, v: Arg) -> Stm {
    let f = match v {
        Arg::Int(_) => Alloc::Array,
        Arg::Ptr(_) => Alloc::ArrayPtr,
    };
    rt(into_ptr(x), Rt::Alloc(f), vec![int(c(n)), v])
}

/// `s` passes as the main statement of a program with two string literals
/// and no functions, with the shapes `shapes` and pointer temporaries of
/// the types `g`.
fn main_ok(shapes: Vec<Shape>, g: Vec<Ty>, s: Stm) -> bool {
    let strs = vec![b"a".to_vec(), b"b".to_vec()];
    let p = Prog {
        strs,
        funs: vec![],
        main: s,
    };
    check_shapes(
        &p,
        &Cert {
            shapes,
            funs: vec![],
            main: g,
        },
    )
}

// ----- records, arrays and nil ---------------------------------------------

/// `type list = {hd: int, tl: list}`
fn list() -> Vec<Shape> {
    vec![record(vec![Ty::Int, Ty::Ref(0)])]
}

#[test]
fn a_record_type_can_refer_to_itself() {
    let l = Ty::Ref(0);
    let ok = |s: Stm| main_ok(list(), vec![l, l], s);
    // l := list{hd = 1, tl = nil}; m := list{hd = 2, tl = l}
    assert!(ok(new_record(0, vec![int(c(1)), ptr(nil())])));
    assert!(ok(new_record(1, vec![int(c(2)), ptr(pt(0))])));
    // l.hd, m := l.tl.tl, l.tl := m
    assert!(ok(mv(0, load(field(pt(0), 0)))));
    assert!(ok(pmv(1, pload(field(pload(field(pt(0), 1)), 1)))));
    assert!(ok(store(field(pt(0), 1), ptr(pt(1)))));
    // the values of the fields, in order, each of its type
    assert!(!ok(new_record(0, vec![ptr(nil()), int(c(1))])));
    assert!(!ok(new_record(0, vec![int(c(1))])));
    assert!(!ok(new_record(0, vec![int(c(1)), ptr(nil()), int(c(2))])));
    // `tl` is not an integer, `hd` not a list, and there is no third field
    assert!(!ok(mv(0, load(field(pt(0), 1)))));
    assert!(!ok(store(field(pt(0), 0), ptr(pt(1)))));
    assert!(!ok(mv(0, load(field(pt(0), 2)))));
    // only a pointer temporary of a record type takes a record
    assert!(!ok(new_record(2, vec![int(c(1)), ptr(nil())])));
    assert!(!ok(rt(into(0), Rt::Alloc(Alloc::Record), vec![])));
    assert!(!ok(rt(None, Rt::Alloc(Alloc::Record), vec![])));
}

#[test]
fn fields_belong_to_records_and_elements_to_arrays() {
    // type r = {n: int, s: string}, type rs = array of r,
    // type ints = array of int
    let shapes = || {
        vec![
            record(vec![Ty::Int, Ty::Str]),
            array(Ty::Ref(0)),
            array(Ty::Int),
        ]
    };
    let g = vec![Ty::Ref(1), Ty::Ref(0), Ty::Str, Ty::Ref(2)];
    let ok = |s: Stm| main_ok(shapes(), g.clone(), s);
    // rs[3] of nil, ints[3] of 0
    assert!(ok(new_array(0, 3, ptr(nil()))));
    assert!(ok(new_array(3, 3, int(c(0)))));
    // an initial value of the element type, and the function of its sort
    assert!(!ok(new_array(0, 3, int(c(0)))));
    assert!(!ok(new_array(3, 3, ptr(nil()))));
    let ints_of = |x: u32, v: Arg| {
        rt(into_ptr(x), Rt::Alloc(Alloc::Array), vec![int(c(3)), v])
    };
    assert!(!ok(ints_of(0, ptr(nil()))));
    // an array is not a record, nor a record an array
    assert!(!ok(new_array(1, 3, ptr(nil()))));
    assert!(!ok(new_record(0, vec![int(c(1)), lit(0)])));
    // s := rs[1].s, ints[ints[0]]
    let s = pload(field(pload(elem(pt(0), c(1))), 1));
    assert!(ok(pmv(2, s)));
    assert!(ok(mv(0, load(elem(pt(3), load(elem(pt(3), c(0))))))));
    // a field of an array, an element of a record or of a string
    assert!(!ok(mv(0, load(field(pt(0), 0)))));
    assert!(!ok(mv(0, load(elem(pt(1), c(0))))));
    assert!(!ok(mv(0, load(elem(pt(2), c(0))))));
    // an element of an array of integers is an integer
    assert!(!ok(store(elem(pt(3), c(0)), ptr(nil()))));
    assert!(ok(store(elem(pt(3), c(0)), int(c(7)))));
}

#[test]
fn nil_has_the_record_types_only() {
    let shapes = || vec![record(vec![Ty::Int]), array(Ty::Int)];
    let g = vec![Ty::Ref(0), Ty::Ref(1), Ty::Str];
    let ok = |s: Stm| main_ok(shapes(), g.clone(), s);
    assert!(ok(pmv(0, nil())));
    assert!(!ok(pmv(1, nil())));
    assert!(!ok(pmv(2, nil())));
    // nor does a field of `nil` have a type
    assert!(!ok(mv(0, load(field(nil(), 0)))));
}

#[test]
fn pointers_are_compared_within_one_type() {
    // two record types with the same fields, and an array type
    let shapes =
        || vec![record(vec![Ty::Int]), record(vec![Ty::Int]), array(Ty::Int)];
    let (a, b, ints) = (Ty::Ref(0), Ty::Ref(1), Ty::Ref(2));
    let g = vec![a, a, b, ints, ints, Ty::Str, Ty::Str];
    let ok = |e: Exp| main_ok(shapes(), g.clone(), mv(0, e));
    assert!(ok(ptr_eq(pt(0), pt(1))));
    assert!(ok(ptr_eq(pt(3), pt(4))));
    assert!(ok(ptr_eq(pt(0), nil())));
    assert!(ok(ptr_eq(nil(), pt(0))));
    // records are told apart by name
    assert!(!ok(ptr_eq(pt(0), pt(2))));
    // `nil` with an array, or with itself
    assert!(!ok(ptr_eq(pt(3), nil())));
    assert!(!ok(ptr_eq(nil(), nil())));
    // strings are compared by their characters
    assert!(!ok(ptr_eq(pt(5), pt(6))));
    assert!(!ok(ptr_eq(PExp::Str(0), PExp::Str(1))));
}

// ----- the library -------------------------------------------------------

#[test]
fn the_library_takes_and_returns_strings() {
    let shapes = || vec![record(vec![Ty::Int])];
    let g = vec![Ty::Str, Ty::Ref(0)];
    let ok = |s: Stm| main_ok(shapes(), g.clone(), s);
    let print = |a: Arg| rt(None, Rt::Sys(Sys::Print), vec![a]);
    assert!(ok(print(lit(1))));
    assert!(ok(print(ptr(pt(0)))));
    // a literal of the program, and a string
    assert!(!ok(print(lit(2))));
    assert!(!ok(print(ptr(pt(1)))));
    assert!(!ok(print(ptr(nil()))));
    assert!(!ok(print(int(c(0)))));
    // results go to temporaries of their types
    let concat = |d| rt(d, Rt::Lib(Lib::Concat), vec![lit(0), ptr(pt(0))]);
    assert!(ok(concat(into_ptr(0))));
    assert!(!ok(concat(into_ptr(1))));
    assert!(!ok(concat(into(0))));
    assert!(ok(rt(into_ptr(0), Rt::Sys(Sys::Getchar), vec![])));
    assert!(ok(rt(into(0), Rt::Lib(Lib::Size), vec![ptr(pt(0))])));
    let eq = |a, b| rt(into(0), Rt::Lib(Lib::StringEq), vec![a, b]);
    assert!(ok(eq(lit(0), lit(1))));
    assert!(!ok(eq(lit(0), ptr(pt(1)))));
    assert!(ok(rt(None, Rt::Sys(Sys::Exit), vec![int(c(0))])));
    assert!(!ok(rt(into(0), Rt::Sys(Sys::Flush), vec![])));
}

// ----- functions ---------------------------------------------------------

/// `function id(r: a): a = r`, with the given types.
fn id(params: Vec<Ty>, result: Ty) -> (Fun, FunTys) {
    let fun = Fun {
        params: vec![Dst::Ptr(0)],
        body: Stm::Nop,
        result: ptr(pt(0)),
    };
    (
        fun,
        FunTys {
            params,
            ptrs: vec![Ty::Ref(0)],
            result,
        },
    )
}

/// Two record types with the same fields, the function `fun`, and `main`
/// with pointer temporaries of types `a` and `b`.
fn with_fun(f: (Fun, FunTys), main: Stm) -> bool {
    let shapes = vec![record(vec![Ty::Int]), record(vec![Ty::Int])];
    let (fun, ft) = f;
    let p = Prog {
        strs: vec![],
        funs: vec![fun],
        main,
    };
    let g = vec![Ty::Ref(0), Ty::Ref(1)];
    check_shapes(
        &p,
        &Cert {
            shapes,
            funs: vec![ft],
            main: g,
        },
    )
}

#[test]
fn calls_follow_the_types_of_the_function() {
    let a = Ty::Ref(0);
    let ok = |s: Stm| with_fun(id(vec![a], a), s);
    assert!(ok(call(into_ptr(0), 0, vec![ptr(pt(0))])));
    assert!(ok(call(into_ptr(0), 0, vec![ptr(nil())])));
    assert!(ok(call(None, 0, vec![ptr(pt(0))])));
    // an argument or result of the other record type
    assert!(!ok(call(into_ptr(0), 0, vec![ptr(pt(1))])));
    assert!(!ok(call(into_ptr(1), 0, vec![ptr(pt(0))])));
    assert!(!ok(call(into(0), 0, vec![ptr(pt(0))])));
    // no function 1, and one argument per parameter
    assert!(!ok(call(None, 1, vec![ptr(pt(0))])));
    assert!(!ok(call(None, 0, vec![])));
    // the parameters and the result must have the types the certificate
    // gives the function
    let b = Ty::Ref(1);
    assert!(!with_fun(id(vec![b], a), Stm::Nop));
    assert!(!with_fun(id(vec![a], b), Stm::Nop));
    assert!(!with_fun(id(vec![], a), Stm::Nop));
}

#[test]
fn the_certificate_covers_every_function_and_temporary() {
    let (fun, _) = id(vec![Ty::Ref(0)], Ty::Ref(0));
    let p = Prog {
        strs: vec![],
        funs: vec![fun],
        main: Stm::Nop,
    };
    let shapes = vec![record(vec![Ty::Int])];
    assert!(!check_shapes(
        &p,
        &Cert {
            shapes,
            funs: vec![],
            main: vec![]
        }
    ));
    // a pointer temporary without a type, or with the type `int`
    let ok = |g: Vec<Ty>| main_ok(list(), g, pmv(1, nil()));
    assert!(ok(vec![Ty::Int, Ty::Ref(0)]));
    assert!(!ok(vec![Ty::Ref(0)]));
    assert!(!ok(vec![Ty::Ref(0), Ty::Int]));
}

// ----- a whole program ---------------------------------------------------

/// What lowering would produce for
///
/// ```tiger
/// let type list = {hd: int, tl: list}
///     type lists = array of list
///     function cons(h: int, t: list): list = list{hd = h, tl = t}
///     function sum(l: list): int =
///       let var s := 0
///       in while l <> nil do (s := s + l.hd; l := l.tl); s end
///     var a := lists[3] of nil
/// in a[0] := cons(1, cons(2, nil));
///    if sum(a[0]) > 2 then print("big\n")
/// end
/// ```
///
/// with `swap` exchanging the arguments of the inner `cons`.
fn lists(swap: bool) -> (Prog, Cert) {
    let (l, ls) = (Ty::Ref(0), Ty::Ref(1));
    let cons = Fun {
        params: vec![Dst::Int(0), Dst::Ptr(0)],
        body: new_record(1, vec![int(t(0)), ptr(pt(0))]),
        result: ptr(pt(1)),
    };
    let cons_tys = FunTys {
        params: vec![Ty::Int, l],
        ptrs: vec![l, l],
        result: l,
    };
    let hd = load(field(pt(0), 0));
    let step = block(vec![
        mv(0, Exp::BinOp(BinOp::Add, Box::new(t(0)), Box::new(hd))),
        pmv(0, pload(field(pt(0), 1))),
    ]);
    let sum = Fun {
        params: vec![Dst::Ptr(0)],
        body: block(vec![
            mv(0, c(0)),
            Stm::While(mk_ptr_ne(pt(0), nil()), Box::new(step)),
        ]),
        result: int(t(0)),
    };
    let sum_tys = FunTys {
        params: vec![l],
        ptrs: vec![l],
        result: Ty::Int,
    };
    let inner = if swap {
        vec![ptr(nil()), int(c(2))]
    } else {
        vec![int(c(2)), ptr(nil())]
    };
    let print = rt(None, Rt::Sys(Sys::Print), vec![lit(0)]);
    let main = block(vec![
        new_array(0, 3, ptr(nil())),
        call(into_ptr(1), 0, inner),
        call(into_ptr(2), 0, vec![int(c(1)), ptr(pt(1))]),
        store(elem(pt(0), c(0)), ptr(pt(2))),
        call(into(0), 1, vec![ptr(pload(elem(pt(0), c(0))))]),
        Stm::If(mk_gt(t(0), c(2)), Box::new(print), Box::new(Stm::Nop)),
    ]);
    let p = Prog {
        strs: vec![b"big\n".to_vec()],
        funs: vec![cons, sum],
        main,
    };
    let shapes = vec![record(vec![Ty::Int, l]), array(l)];
    let funs = vec![cons_tys, sum_tys];
    let cert = Cert {
        shapes,
        funs,
        main: vec![ls, l, l],
    };
    (p, cert)
}

#[test]
fn a_lowered_program_passes_before_and_after_optimisation() {
    let (p, cert) = lists(false);
    assert!(check_shapes(&p, &cert));
    let passes = vec![
        Pass::Simplify,
        Pass::FoldBranches,
        Pass::Unroll { max_body: 20 },
    ];
    for overflow in [Overflow::Wrap, Overflow::Trap] {
        for width in [Width::W64, Width::W32] {
            let (p, cert) = lists(false);
            let q = optimize_prog(&passes, p, Mode { width, overflow });
            assert!(check_shapes(&q, &cert), "{q:?}");
        }
    }
    let (p, cert) = lists(true);
    assert!(!check_shapes(&p, &cert));
}
