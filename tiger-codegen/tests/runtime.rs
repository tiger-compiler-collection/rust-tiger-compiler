//! Differential tests of the emitter and the runtime library together:
//! the native code calls the ABI layer of `tiger-lib`, as a compiled
//! program does. The LIR interpreter of `tiger-testkit` runs each program
//! with the testkit's runtime. LLVM's JIT runs the native code in a child
//! process, on standard output and input, with the layer's own error
//! handler and `exit`, and the case's input on standard input. The two
//! runs must end in the same way, after the same output:
//!
//! - `ret`: code 0, and the same results (below), which the child writes
//!   on standard error;
//! - a fault, or no room: code 1, and `tiger: <message>` on standard
//!   error;
//! - `exit(i)`: code `i`, as the OS keeps it.
//!
//! A program cannot see an address. It can only test whether a pointer is
//! `nil`, whether two pointers point to the same object (`PtrEq`), and
//! read what an object holds. So the results are compared up to a renaming
//! of the objects: a walk from the harness's temporaries and the test's
//! blocks, by the types of the values, names each object that the runtime
//! made by the order in which it first meets it, and writes its contents
//! then. The two walks give the same text exactly when a one-to-one map
//! between the objects that they reach keeps the literals and the test's
//! blocks, takes each pointer of one run to the pointer in the same place
//! of the other, and keeps the integers and the characters. Strings are
//! renamed as well: Tiger cannot tell two strings with the same characters
//! apart (its `=` on strings is `string_eq`), but LIR's `PtrEq` can.
//!
//! Each case runs in a child of its own: each needs a new runtime, and
//! most end the process. This test has no harness, so that standard
//! output is the program's alone. Half of the cases go through LLVM's
//! `default<O2>` before the JIT. To look into case 12 of `calls`, with its
//! LIR, its module and what the interpreter does: `RT_CASE="calls 12"
//! cargo test -p tiger-codegen --test runtime`.
//!
//! The suite `exe` runs its programs as the compiler's output runs: each
//! becomes an object file for the host's target, with the case's cap as
//! `tiger_heap_cap`, which `cc` links with the runtime's static library
//! into an executable. The library, with its feature `entry`, is built and
//! installed under `CARGO_TARGET_TMPDIR`, as `cargo tiger-install` does.
//! The test sets `LIBRARY_PATH` to a directory with a `libSystem.tbd` that
//! `ld` cannot read, which stops each link that passes the variable on.
//!
//! The suite `spim` runs its programs, with 32-bit words, on SPIM: each
//! becomes LLVM's assembly for `mipsel-unknown-spim`, which
//! `tiger_codegen::spim::join` joins with the runtime's assembly and its
//! system layer `sys.s` (installed like the library) into the one file
//! that `spim -delayed_branches` runs, with the segments that the file
//! needs for the case's cap.  The suite is left out, and says so, when
//! `spim` is not on the `PATH`.

use std::collections::HashMap;
use std::error::Error;
use std::fmt::{self, Write as _};
use std::io::{Read, Write};
use std::path::{Path, PathBuf};
use std::process::{self, Command, Stdio};
use std::sync::{Mutex, OnceLock};
use std::time::{Duration, Instant};
use std::{env, fs, thread};

use inkwell::context::Context;
use inkwell::execution_engine::ExecutionEngine;
use inkwell::module::Module;
use inkwell::passes::PassBuilderOptions;
use tiger_codegen::spim::{self, Part};
use tiger_codegen::{
    FAULT, MAIN, Target, add_heap_cap, configure, emit, fun_symbol, link,
    rt_symbol, write_assembly, write_object,
};
use tiger_lib::abi::{self, OUT_OF_MEMORY, fault_message};
use tiger_lib::io::Io;
use tiger_opt::compile::{LProg, compile};
use tiger_opt::ir::{Alloc, Arg, Dst, Exp, Lib, PExp, Prog, Rt, Stm, Sys};
use tiger_opt::lir::{LArg, LDst, LRt, Opd};
use tiger_opt::sem::{Mode, Width};
use tiger_opt::shape::{Shape, Ty};
use tiger_testkit::lir::{GraphEnd, read_bytes, run_graph, run_lprog};
use tiger_testkit::random::*;
use tiger_testkit::state::{
    Event, Obj, State, V, block_addr, literal, read, start,
};

mod support;
use support::{
    Blocks, HarnessFn, harness, jit, literal_addrs, literal_fun, out_block,
};

/// The jumps and calls that the interpreter makes before it stops a case.
/// The tests leave out a case that does not end in time.
const FUEL: u64 = 20_000;

/// The variable that tells a child which case to run.
const CHILD: &str = "TIGER_RT_CHILD";

/// The cap of a case whose generator leaves the room unlimited.
const CAP: i64 = 1 << 16;

/// The time a case may take in a child.
const CASE_TIME: Duration = Duration::from_secs(10);

// ===== the runtime ==========================================================

/// The functions of the runtime.
const RT: [LRt; 15] = [
    LRt::Sys(Sys::Print),
    LRt::Sys(Sys::Flush),
    LRt::Sys(Sys::Getchar),
    LRt::Sys(Sys::Exit),
    LRt::Lib(Lib::Ord),
    LRt::Lib(Lib::Chr),
    LRt::Lib(Lib::Size),
    LRt::Lib(Lib::Substring),
    LRt::Lib(Lib::Concat),
    LRt::Lib(Lib::Not),
    LRt::Lib(Lib::StringEq),
    LRt::Lib(Lib::StringCmp),
    LRt::AllocRecord,
    LRt::InitArray,
    LRt::InitArrayPtr,
];

/// A string that the native code passes.
type S = *const u8;
/// An object that the runtime makes, or a pointer that it keeps.
type P = *mut u8;

/// The address of the export of the ABI layer for `f`. Each cast states
/// the type of the export, as the declaration of `f` in the module has it:
/// a change of the layer's types stops this test from compiling.
fn export(f: LRt) -> usize {
    use abi::*;
    match f {
        LRt::Sys(Sys::Print) => {
            (tiger_lib_print as unsafe extern "C" fn(S)) as usize
        }
        LRt::Sys(Sys::Flush) => (tiger_lib_flush as extern "C" fn()) as usize,
        LRt::Sys(Sys::Getchar) => {
            (tiger_lib_getchar as extern "C" fn() -> P) as usize
        }
        LRt::Sys(Sys::Exit) => {
            (tiger_lib_exit as extern "C" fn(i64) -> !) as usize
        }
        LRt::Lib(Lib::Ord) => {
            (tiger_lib_ord as unsafe extern "C" fn(S) -> i64) as usize
        }
        LRt::Lib(Lib::Chr) => {
            (tiger_lib_chr as extern "C" fn(i64) -> P) as usize
        }
        LRt::Lib(Lib::Size) => {
            (tiger_lib_size as unsafe extern "C" fn(S) -> i64) as usize
        }
        LRt::Lib(Lib::Substring) => {
            (tiger_lib_substring as unsafe extern "C" fn(S, i64, i64) -> P)
                as usize
        }
        LRt::Lib(Lib::Concat) => {
            (tiger_lib_concat as unsafe extern "C" fn(S, S) -> P) as usize
        }
        LRt::Lib(Lib::Not) => {
            (tiger_lib_not as extern "C" fn(i64) -> i64) as usize
        }
        LRt::Lib(Lib::StringEq) => {
            (tiger_lib_string_eq as unsafe extern "C" fn(S, S) -> i64) as usize
        }
        LRt::Lib(Lib::StringCmp) => {
            (tiger_lib_string_cmp as unsafe extern "C" fn(S, S) -> i64) as usize
        }
        LRt::AllocRecord => {
            (tiger_lib_alloc_record as extern "C" fn(i64) -> P) as usize
        }
        LRt::InitArray => {
            (tiger_lib_init_array as extern "C" fn(i64, i64) -> P) as usize
        }
        LRt::InitArrayPtr => {
            (tiger_lib_init_array_ptr as extern "C" fn(i64, P) -> P) as usize
        }
    }
}

/// Map each function of the runtime that the module declares to its
/// export, and the error handler to the layer's. Every function that the
/// module declares must be one of them, so that the native code calls
/// nothing else.
fn bind(module: &Module, ee: &ExecutionEngine) {
    let mut bound = vec![];
    for f in RT {
        if let Some(g) = module.get_function(rt_symbol(f)) {
            ee.add_global_mapping(&g, export(f));
            bound.push(rt_symbol(f));
        }
    }
    if let Some(g) = module.get_function(FAULT) {
        let fault = abi::tiger_lib_fault as extern "C" fn(i32) -> !;
        ee.add_global_mapping(&g, fault as usize);
        bound.push(FAULT);
    }
    for g in module.get_functions() {
        let name = g.get_name().to_str().unwrap();
        let declared = g.count_basic_blocks() == 0;
        let known = name.starts_with("llvm.") || bound.contains(&name);
        assert!(!declared || known, "{name} is declared, but not bound");
    }
}

// ===== cases ================================================================

struct Case {
    m: Mode,
    lp: LProg,
    /// Run `default<O2>` on the module before the JIT.
    opt: bool,
    input: Vec<u8>,
    /// The cap of the heap in bytes, on both sides.
    cap: i64,
    run: Run,
}

enum Run {
    /// `tiger_main()`, as the entry of the runtime calls it.
    Main,
    /// Function `h` on the integers `ints`, the pointers `ptrs` (addresses
    /// in the interpreter's state) and the last of `blocks`. Functions
    /// `lits` to `lits + 2` return the string literals.
    Harness {
        h: usize,
        lits: usize,
        ints: [i64; 4],
        ptrs: [u64; 4],
        blocks: Vec<Obj>,
        /// The type of each block, ...
        types: Vec<Ty>,
        /// ... of these shapes.
        shapes: Vec<Shape>,
    },
}

/// The suites, with the number of cases of each:
/// - `calls`: straight-line calls of the runtime on strings, the input,
///   `exit`, and the runtime's faults;
/// - `flow`: control flow with output, input and strings that grow;
/// - `alloc`: records and arrays, `nil`, bounds and negative sizes;
/// - `rooms`: objects of every kind, with the cap that they take;
/// - `funs`: calls of Tiger functions that call the runtime, from the
///   harness;
/// - `main`: the same from `tiger_main`;
/// - `exe`: programs like those of `main`, as executables, each with the
///   cap that its run takes. Few: macOS checks each new executable when
///   it first starts, one at a time, for about 0.15 s.
/// - `spim`: programs with 32-bit words on SPIM, each with the cap that
///   its run takes: like those of `main`, and those of `calls` and
///   `rooms` from `tiger_main` (`spim_calls`, `spim_rooms`).
///
/// The cap of a case is the one that its generator gives (`CAP` for no
/// cap), or a small one, or the one that its run takes (`tighten`).
const SUITES: [(&str, usize); 8] = [
    ("calls", 400),
    ("flow", 200),
    ("alloc", 300),
    ("rooms", 200),
    ("funs", 200),
    ("main", 200),
    (EXE, 60),
    (SPIM, 150),
];

/// The cap for the room that a generator leaves.
fn cap(room: u64) -> i64 {
    if room == u64::MAX { CAP } else { room as i64 }
}

/// One case in `one_in` gets a cap from its own run: the room that the
/// run takes under `CAP`, or one byte less, so that its last object does
/// not fit. A side that charges an object more or less room than the
/// other then ends in another way.
fn tighten(c: &mut Case, r: &mut Rng, one_in: u64) {
    if r.below(one_in) != 0 {
        return;
    }
    c.cap = CAP;
    let (_, st) = interpret(c);
    let used = CAP - st.room as i64;
    c.cap = (used - r.below(2) as i64).max(0);
}

/// A short input.
fn gen_input(r: &mut Rng) -> Vec<u8> {
    (0..r.below(4))
        .map(|_| b"xy\n"[r.below(3) as usize])
        .collect()
}

/// A short input, and half of the time a cap below `small`.
fn world(r: &mut Rng, st: &mut State, small: u64) {
    st.input = gen_input(r);
    if r.below(2) == 0 {
        st.room = r.below(small);
    }
}

/// Objects of every kind, none of which faults: records in a list (in
/// pointer temporary 0), arrays of integers (2) and of records (3), and
/// strings (1).
fn gen_rooms(r: &mut Rng) -> Stm {
    let int = |r: &mut Rng| Arg::Int(Exp::Const(VALUES[r.below(9) as usize]));
    let c = |v: u64| Arg::Int(Exp::Const(v as i64));
    let p = |x: u32| Arg::Ptr(PExp::Temp(x));
    let call =
        |x: u32, f: Rt, a: Vec<Arg>| Stm::RtCall(Some(Dst::Ptr(x)), f, args(a));
    let mut s = Stm::Nop;
    for _ in 0..2 + r.below(7) {
        let lit = Arg::Ptr(PExp::Str(r.below(3) as u32));
        let a = match r.below(7) {
            0 => call(0, Rt::Alloc(Alloc::Record), vec![int(r), int(r), p(0)]),
            1 => call(2, Rt::Alloc(Alloc::Array), vec![c(r.below(4)), int(r)]),
            2 => call(3, Rt::Alloc(Alloc::ArrayPtr), vec![c(r.below(4)), p(0)]),
            3 => call(1, Rt::Lib(Lib::Chr), vec![c(r.below(256))]),
            4 => call(1, Rt::Lib(Lib::Concat), vec![p(1), lit]),
            5 => {
                // in "abc"
                let i = r.below(4);
                let a = vec![Arg::Ptr(PExp::Str(1)), c(i), c(r.below(4 - i))];
                call(1, Rt::Lib(Lib::Substring), a)
            }
            _ => call(1, Rt::Sys(Sys::Getchar), vec![]),
        };
        s = seq(s, a);
    }
    s
}

/// `main` sets temporaries `0..4`, runs `body`, then prints the string in
/// each pointer temporary of `shown`: a program on SPIM shows its results
/// only by what it writes.
fn spim_program(main: Stm, body: Stm, shown: &[u32]) -> Prog {
    let print = |x: u32| {
        let s = args(vec![Arg::Ptr(PExp::Temp(x))]);
        Stm::RtCall(None, Rt::Sys(Sys::Print), s)
    };
    let shown = shown.iter().fold(Stm::Nop, |s, &x| seq(s, print(x)));
    Prog {
        strs: LITS.iter().map(|s| s.to_vec()).collect(),
        funs: vec![],
        main: seq(seq(main, body), shown),
    }
}

/// The runtime's calls of `calls` from `tiger_main`, on temporaries set as
/// `gen_str_init` sets them; half of them end with `exit` after they print,
/// with a code that SPIM's exit code keeps or cuts.
fn spim_calls(r: &mut Rng) -> Prog {
    let mut init = Stm::Nop;
    for t in 0..4 {
        init = seq(init, Stm::Move(t, Exp::Const(r.below(4) as i64)));
        let s = match r.below(4) {
            0 => PExp::Nil,
            k => PExp::Str(k as u32 - 1),
        };
        init = seq(init, Stm::PMove(t, s));
    }
    let mut p = spim_program(init, gen_cstm(r, 4), &[0, 1, 2, 3]);
    if r.below(2) == 0 {
        let code = [0, 1, 7, 255, 256, -1, 1000][r.below(7) as usize];
        let code = args(vec![Arg::Int(Exp::Const(code))]);
        p.main = seq(p.main, Stm::RtCall(None, Rt::Sys(Sys::Exit), code));
    }
    p
}

/// The objects of `rooms` from `tiger_main`: an empty list of records and
/// no arrays yet, and a literal string.
fn spim_rooms(r: &mut Rng) -> Prog {
    let lit = PExp::Str(r.below(3) as u32);
    let init = [(0, PExp::Nil), (1, lit), (2, PExp::Nil), (3, PExp::Nil)]
        .into_iter()
        .fold(Stm::Nop, |s, (x, p)| seq(s, Stm::PMove(x, p)));
    spim_program(init, gen_rooms(r), &[1])
}

/// Case `i` of `suite`.
fn case(suite: &str, i: usize) -> Case {
    // from the suite's name, so that each suite keeps its cases
    let seed = suite.bytes().fold(0u64, |h, b| h * 31 + b as u64) as u32;
    let seed = seed as u64;
    let mut r =
        Rng((seed << 32 | i as u64).wrapping_mul(0x9e37_79b9_7f4a_7c15) | 1);
    // the 64-bit modes, or the 32-bit ones on SPIM
    let m = MODES[i % 2 + if suite == SPIM { 2 } else { 0 }];
    let opt = i / 2 % 2 == 1;
    let passes = gen_passes(&mut r);
    let strs: Vec<Vec<u8>> = LITS.iter().map(|s| s.to_vec()).collect();
    let strings = vec![Ty::Str; 4];
    let (funs, body, init, mut blocks, mut types, ptr_tys, mut shapes) =
        match suite {
            "calls" => {
                let body = gen_cstm(&mut r, 4);
                let init = gen_str_init(&mut r, m);
                (vec![], body, init, vec![], vec![], strings, vec![])
            }
            "flow" => {
                let body = gen_flow(&mut r, 4, 0);
                let mut init = gen_init(&mut r, m);
                world(&mut r, &mut init, 100);
                (vec![], body, init, vec![], vec![], strings, vec![])
            }
            "alloc" => {
                let body = gen_astm(&mut r, 4);
                let mut init = gen_heap_init(&mut r, m);
                world(&mut r, &mut init, 200);
                let blocks = (0..5).map(|j| init.mem[&block_addr(j)].clone());
                let types = [0, 0, 0, 1, 2].map(Ty::Ref).to_vec();
                let cert = heap_cert();
                let blocks = blocks.collect();
                (vec![], body, init, blocks, types, cert.main, cert.shapes)
            }
            "rooms" => {
                let body = gen_rooms(&mut r);
                let mut init = gen_heap_init(&mut r, m);
                init.input = gen_input(&mut r);
                let lit = literal(r.below(3) as u32);
                let ptrs = [block_addr(0), lit, block_addr(3), block_addr(4)];
                for (x, a) in ptrs.into_iter().enumerate() {
                    init.ptrs.insert(x as u32, a);
                }
                let blocks = (0..5).map(|j| init.mem[&block_addr(j)].clone());
                let types = [0, 0, 0, 1, 2].map(Ty::Ref).to_vec();
                let cert = heap_cert();
                let ptr_tys = vec![Ty::Ref(0), Ty::Str, Ty::Ref(1), Ty::Ref(2)];
                let blocks = blocks.collect();
                (vec![], body, init, blocks, types, ptr_tys, cert.shapes)
            }
            "funs" => {
                let (p, _) = gen_fprog(&mut r);
                let init = gen_str_init(&mut r, m);
                (p.funs, p.main, init, vec![], vec![], strings, vec![])
            }
            _ => {
                let p = match (suite, i % 3) {
                    (SPIM, 1) => spim_calls(&mut r),
                    (SPIM, 2) => spim_rooms(&mut r),
                    _ => gen_source(&mut r).0,
                };
                let mut init = State::default();
                world(&mut r, &mut init, 100);
                let lp = compile(&passes, p, m).expect("compiles");
                let mut c = Case {
                    m,
                    lp,
                    opt,
                    input: init.input,
                    cap: cap(init.room),
                    run: Run::Main,
                };
                let one_in = if suite == EXE || suite == SPIM { 1 } else { 3 };
                tighten(&mut c, &mut r, one_in);
                return c;
            }
        };
    // the harness's block: four integers, then the pointer temporaries
    let fields = [Ty::Int; 4].into_iter().chain(ptr_tys).collect();
    types.push(Ty::Ref(shapes.len() as u32));
    shapes.push(Shape::Record(fields));
    blocks.push(out_block());
    let mut funs = funs;
    let h = funs.len();
    funs.push(harness(body));
    funs.extend((0..3).map(literal_fun));
    let prog = Prog {
        strs,
        funs,
        main: Stm::Nop,
    };
    let lp = compile(&passes, prog, m).expect("compiles");
    let mut c = Case {
        m,
        lp,
        opt,
        input: init.input.clone(),
        cap: cap(init.room),
        run: Run::Harness {
            h,
            lits: h + 1,
            ints: [0, 1, 2, 3].map(|t| init.regs[&t]),
            ptrs: [0, 1, 2, 3].map(|x| init.ptrs[&x]),
            blocks,
            types,
            shapes,
        },
    };
    let one_in = if suite == "rooms" { 1 } else { 3 };
    tighten(&mut c, &mut r, one_in);
    c
}

// ===== results ==============================================================

/// A memory that the walk reads: the interpreter's, or the native one.
trait Heap {
    /// The address of block `j` of the test.
    fn block(&self, j: usize) -> u64;
    /// The name of the object at `a` if it is a literal (`s0` to `s2`) or
    /// a block of the test (`b0`, ...).
    fn fixed(&self, a: u64) -> Option<String>;
    /// Word `k` of the object at `a`.
    fn word(&self, a: u64, k: usize) -> u64;
    /// The characters of the string at `a`.
    fn chars(&self, a: u64) -> Vec<u8>;
}

/// The name of the object at address `a` of the interpreter's state, if it
/// is a literal or one of the `n` blocks of the test.
fn fixed_name(a: u64, n: usize) -> Option<String> {
    if let Some(k) = (0..3).find(|&k| literal(k) == a) {
        return Some(format!("s{k}"));
    }
    let j = (0..n).find(|&j| block_addr(j as u64) == a)?;
    Some(format!("b{j}"))
}

/// The interpreter's state after a run, with `n` blocks of the test.
struct Interp<'a> {
    st: &'a State,
    m: Mode,
    n: usize,
}

impl Heap for Interp<'_> {
    fn block(&self, j: usize) -> u64 {
        block_addr(j as u64)
    }

    fn fixed(&self, a: u64) -> Option<String> {
        fixed_name(a, self.n)
    }

    fn word(&self, a: u64, k: usize) -> u64 {
        read_bytes(self.st, a, 8 * k, self.m)
    }

    fn chars(&self, a: u64) -> Vec<u8> {
        self.st.bytes[&a][8..].to_vec()
    }
}

/// Native memory after a run, with the test's blocks.
struct Native<'a> {
    blocks: &'a Blocks,
    n: usize,
}

/// The longest string or array that the walk reads in native memory: a
/// longer one is a wrong pointer.
const LONGEST: u64 = 1 << 20;

impl Heap for Native<'_> {
    fn block(&self, j: usize) -> u64 {
        self.blocks.addr(j)
    }

    fn fixed(&self, a: u64) -> Option<String> {
        fixed_name(self.blocks.back(a)?, self.n)
    }

    fn word(&self, a: u64, k: usize) -> u64 {
        // Safety: the walk reads the objects that the types give.
        unsafe { (a as *const u64).add(k).read() }
    }

    fn chars(&self, a: u64) -> Vec<u8> {
        let n = self.word(a, 0);
        if n > LONGEST {
            return format!("<a length of {n}>").into_bytes();
        }
        let p = (a + 8) as *const u8;
        // Safety: a string of `n` characters is at `a`.
        unsafe { std::slice::from_raw_parts(p, n as usize).to_vec() }
    }
}

/// A walk of the objects that a run's results reach, which writes them
/// as text. An integer is its value; a pointer is `nil`, the name of a
/// literal or of a block of the test, or `#n` for the `n`th other object
/// that the walk meets, with its contents the first time.
struct Walk<'a, H> {
    heap: &'a H,
    shapes: &'a [Shape],
    names: HashMap<u64, usize>,
    text: String,
}

impl<H: Heap> Walk<'_, H> {
    /// A value of type `ty`.
    fn value(&mut self, ty: Ty, v: u64) {
        if let Ty::Int = ty {
            write!(self.text, "{}", v as i64).unwrap();
        } else if v == 0 {
            self.text.push_str("nil");
        } else if let Some(name) = self.heap.fixed(v) {
            self.text.push_str(&name);
        } else if let Some(n) = self.names.get(&v) {
            write!(self.text, "#{n}").unwrap();
        } else {
            let n = self.names.len();
            self.names.insert(v, n);
            write!(self.text, "#{n} ").unwrap();
            self.contents(ty, v);
        }
    }

    /// The contents of the object at `a`, of type `ty`.
    fn contents(&mut self, ty: Ty, a: u64) {
        let shapes = self.shapes;
        match ty {
            Ty::Int => unreachable!("an integer is not an object"),
            Ty::Str => {
                let s = self.heap.chars(a);
                write!(self.text, "\"{}\"", s.escape_ascii()).unwrap();
            }
            Ty::Ref(k) => match &shapes[k as usize] {
                Shape::Record(fields) => {
                    self.text.push('{');
                    for (i, &f) in fields.iter().enumerate() {
                        if i > 0 {
                            self.text.push_str(", ");
                        }
                        self.value(f, self.heap.word(a, i));
                    }
                    self.text.push('}');
                }
                Shape::Array(elem) => {
                    let n = self.heap.word(a, 0);
                    self.text.push('[');
                    if n > LONGEST {
                        write!(self.text, "a length of {n}").unwrap();
                    } else {
                        for i in 0..n as usize {
                            if i > 0 {
                                self.text.push_str(", ");
                            }
                            self.value(*elem, self.heap.word(a, 1 + i));
                        }
                    }
                    self.text.push(']');
                }
            },
        }
    }
}

/// The results of a harness that returns `r`, as text: `r`, then the
/// contents of each block of the test, of the types `types`.
fn results(r: i64, heap: &impl Heap, types: &[Ty], shapes: &[Shape]) -> String {
    let mut w = Walk {
        heap,
        shapes,
        names: HashMap::new(),
        text: format!("ret {r}"),
    };
    for (j, &ty) in types.iter().enumerate() {
        write!(w.text, "; b{j} ").unwrap();
        w.contents(ty, heap.block(j));
    }
    w.text.push('\n');
    w.text
}

// ===== the interpreter ======================================================

/// How a process ends: its exit code (`None` for a signal), and what it
/// writes.
#[derive(PartialEq)]
struct End {
    code: Option<i32>,
    out: Vec<u8>,
    err: Vec<u8>,
}

impl fmt::Debug for End {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        let show = |s: &[u8]| {
            let t = s.escape_ascii().to_string();
            match t.char_indices().nth(400) {
                Some((k, _)) => format!("{}... ({} bytes)", &t[..k], s.len()),
                None => t,
            }
        };
        let code = self.code.map_or("a signal".to_string(), |c| c.to_string());
        write!(f, "code {code}\n    out \"{}\"", show(&self.out))?;
        write!(f, "\n    err \"{}\"", show(&self.err))
    }
}

/// How the interpreter ends a program.
#[derive(Clone, Copy, Debug)]
enum Kind {
    Ret,
    Fault,
    Exit,
    OutOfMemory,
}

/// The exit code that the OS keeps of `exit(i)`.
fn kept(i: i128) -> i32 {
    if cfg!(unix) {
        (i & 0xff) as i32
    } else {
        i as i32
    }
}

/// Run the program of `c` in the interpreter: how it ends, and the state
/// then.
fn interpret(c: &Case) -> (GraphEnd, State) {
    let m = c.m;
    let mut st = start(&c.lp.strs, &c.input, m);
    st.room = c.cap as u64;
    let end = match &c.run {
        Run::Main => run_lprog(&c.lp, &mut st, FUEL, m),
        Run::Harness {
            h,
            ints,
            ptrs,
            blocks,
            ..
        } => {
            put_blocks(&mut st, blocks.clone(), m);
            let f = &c.lp.funs[*h];
            let out = block_addr(blocks.len() as u64 - 1);
            let args = ints.map(V::I).into_iter();
            let args = args.chain(ptrs.map(V::P)).chain([V::P(out)]);
            for (p, v) in f.params.iter().zip(args) {
                match (*p, v) {
                    (LDst::Int(r), V::I(i)) => {
                        st.regs.insert(r, i);
                    }
                    (LDst::Ptr(r), V::P(a)) => {
                        st.ptrs.insert(r, a);
                    }
                    _ => panic!("a parameter of the wrong sort"),
                }
            }
            run_graph(&c.lp.funs, &f.blocks, &mut st, FUEL, m)
        }
    };
    (end, st)
}

/// How the program of `c` ends. `None` if it does not end in time.
fn expect(c: &Case) -> Option<(Kind, End)> {
    let (end, st) = interpret(c);
    let out = st.events.iter().filter_map(|e| match e {
        Event::Out(s) => Some(s.as_slice()),
        _ => None,
    });
    let out = out.collect::<Vec<_>>().concat();
    let error = |msg: &str| format!("tiger: {msg}\n").into_bytes();
    let (kind, code, err) = match end {
        GraphEnd::Ret => (Kind::Ret, 0, ret_results(c, &st)),
        GraphEnd::Fault(f) => (Kind::Fault, 1, error(fault_message(f))),
        GraphEnd::OutOfMemory => (Kind::OutOfMemory, 1, error(OUT_OF_MEMORY)),
        GraphEnd::Exit(i) => (Kind::Exit, kept(i), vec![]),
        GraphEnd::Timeout => return None,
        GraphEnd::Undefined(why) => panic!("the interpreter ends in {why}"),
    };
    let code = Some(code);
    Some((kind, End { code, out, err }))
}

/// What the child writes when the program of `c` returns, in state `st`.
fn ret_results(c: &Case, st: &State) -> Vec<u8> {
    let Run::Harness {
        h,
        blocks,
        types,
        shapes,
        ..
    } = &c.run
    else {
        return vec![];
    };
    let r = match c.lp.funs[*h].result {
        LArg::Int(Opd::Reg(r)) => read(st, r, c.m) as i64,
        LArg::Int(Opd::Imm(v)) => v,
        LArg::Ptr(_) => panic!("a pointer result"),
    };
    let heap = Interp {
        st,
        m: c.m,
        n: blocks.len(),
    };
    results(r, &heap, types, shapes).into_bytes()
}

// ===== the native run (in a child) ==========================================

/// Run case `spec` (`<suite> <i>`) natively, and end the process as the
/// program ends.
fn child(spec: &str) -> ! {
    let (suite, i) = spec.split_once(' ').unwrap();
    let c = case(suite, i.parse().unwrap());
    let cx = Context::create();
    let keep = match c.run {
        Run::Harness { h, lits, .. } => vec![h, lits, lits + 1, lits + 2],
        Run::Main => vec![],
    };
    let (module, ee) = jit(&cx, &c.lp, &keep, c.opt);
    bind(&module, &ee);
    let Run::Harness {
        h,
        lits,
        ints,
        ptrs,
        blocks,
        types,
        shapes,
    } = &c.run
    else {
        // Safety: `tiger_main` has this type.
        let main = unsafe { ee.get_function::<unsafe extern "C" fn()>(MAIN) };
        // Safety: it is the main of a compiled program.
        unsafe { abi::run(c.cap, main.unwrap().as_raw()) }
    };
    let b = Blocks::place(blocks, literal_addrs(&ee, *lits), c.m);
    let [p, q, s, t] = ptrs.map(|a| b.native(a));
    let out = b.addr(blocks.len() - 1);
    // Safety: the harness has this type: four `i64`, then five `ptr`.
    let f = unsafe { ee.get_function::<HarnessFn>(&fun_symbol(*h)) };
    let f = f.unwrap();
    abi::start(c.cap, Io::std()).unwrap();
    let [a, b2, d, e] = *ints;
    let r = unsafe { f.call(a, b2, d, e, p, q, s, t, out) };
    // walk the objects before the runtime that made them finishes
    let heap = Native {
        blocks: &b,
        n: blocks.len(),
    };
    let text = results(r, &heap, types, shapes);
    abi::finish();
    eprint!("{text}");
    process::exit(0)
}

// ===== the executables ======================================================

/// The suite whose cases run as executables.
const EXE: &str = "exe";

/// The directory for the executables and the runtime's library.
fn tmp() -> &'static Path {
    Path::new(env!("CARGO_TARGET_TMPDIR"))
}

/// The runtime for `target`, installed under `CARGO_TARGET_TMPDIR`: its
/// directory.
fn install(target: Target) -> PathBuf {
    let build = tmp().join("runtime-build");
    let prefix = tmp().join("installed");
    tiger_install::install(target.name(), &build, &prefix).unwrap()
}

/// The runtime's static library with C's `main`, installed once.
fn runtime_lib() -> &'static Path {
    static LIB: OnceLock<PathBuf> = OnceLock::new();
    LIB.get_or_init(|| {
        let t = Target::host().expect("the host is a target");
        install(t).join(t.runtime_files()[0])
    })
}

/// The executable of `c` for the host's target, named `name`.
fn build_exe(c: &Case, name: &str) -> Result<PathBuf, Box<dyn Error>> {
    let t = Target::host().expect("the host is a target");
    let same = (c.m.width, t.width());
    let same =
        matches!(same, (Width::W32, Width::W32) | (Width::W64, Width::W64));
    assert!(same, "a case for the host's word size");
    let cx = Context::create();
    let module = emit(&cx, &c.lp, t.width(), name)?;
    let tm = t.machine()?;
    configure(&module, &tm);
    add_heap_cap(&module, c.cap, t.width())?;
    if c.opt {
        let opts = PassBuilderOptions::create();
        module.run_passes("default<O2>", &tm, opts)?;
    }
    let dir = tmp().join("exe");
    fs::create_dir_all(&dir)?;
    let obj = dir.join(format!("{name}.o"));
    write_object(&tm, &module, &obj)?;
    let exe = dir.join(name);
    let said = link(t, &[&obj], runtime_lib(), &exe)?;
    fs::remove_file(&obj)?;
    if !said.is_empty() {
        return Err(format!("the linker warns:\n{said}").into());
    }
    Ok(exe)
}

/// Run case `i` of `suite` as an executable, on input `input`.
fn run_exe(suite: &str, i: usize, input: &[u8]) -> End {
    let c = case(suite, i);
    match build_exe(&c, &format!("{suite}-{i}")) {
        Ok(exe) => {
            let end = run(Command::new(&exe), input);
            fs::remove_file(&exe).unwrap();
            end
        }
        Err(e) => End {
            code: None,
            out: vec![],
            err: format!("no executable: {e}").into_bytes(),
        },
    }
}

// ===== SPIM =================================================================

/// The suite whose cases run on SPIM.
const SPIM: &str = "spim";

/// Whether `spim` is on the `PATH`.
fn spim_installed() -> bool {
    let path = env::var_os("PATH").unwrap_or_default();
    env::split_paths(&path).any(|d| d.join("spim").is_file())
}

/// The runtime for SPIM: its assembly and its system layer, installed
/// once.
fn spim_runtime() -> &'static (String, String) {
    static RT: OnceLock<(String, String)> = OnceLock::new();
    RT.get_or_init(|| {
        let dir = install(Target::MipselUnknownSpim);
        let read = |f: &str| fs::read_to_string(dir.join(f)).unwrap();
        (read("runtime.s"), read("sys.s"))
    })
}

/// The file for SPIM of `c`, named `name`, and SPIM's options for it.
fn build_spim(
    c: &Case,
    name: &str,
) -> Result<(PathBuf, [String; 4]), Box<dyn Error>> {
    let t = Target::MipselUnknownSpim;
    let cx = Context::create();
    let module = emit(&cx, &c.lp, t.width(), name)?;
    let tm = t.machine()?;
    configure(&module, &tm);
    add_heap_cap(&module, c.cap, t.width())?;
    if c.opt {
        let opts = PassBuilderOptions::create();
        module.run_passes("default<O2>", &tm, opts)?;
    }
    let asm = write_assembly(&tm, &module)?;
    let (runtime, sys) = spim_runtime();
    let parts = [
        Part {
            tag: "p",
            asm: &asm,
        },
        Part {
            tag: "r",
            asm: runtime,
        },
    ];
    let joined = spim::join(&parts, sys)?;
    let cap = u32::try_from(c.cap)?;
    let (text, data) = joined.segments(cap).ok_or("no room for the cap")?;
    let options = ["-stext", &text.to_string(), "-ldata", &data.to_string()];
    let dir = tmp().join("spim");
    fs::create_dir_all(&dir)?;
    let path = dir.join(format!("{name}.s"));
    fs::write(&path, joined.file)?;
    Ok((path, options.map(String::from)))
}

/// Run case `i` of `suite` on SPIM, on input `input`.
fn run_spim(suite: &str, i: usize, input: &[u8]) -> End {
    let c = case(suite, i);
    match build_spim(&c, &format!("{suite}-{i}")) {
        Ok((file, options)) => {
            let mut cmd = Command::new("spim");
            cmd.args(["-quiet", "-delayed_branches"])
                .args(options)
                .arg("-file")
                .arg(&file);
            let end = run(cmd, input);
            fs::remove_file(&file).unwrap();
            end
        }
        Err(e) => End {
            code: None,
            out: vec![],
            err: format!("no file for SPIM: {e}").into_bytes(),
        },
    }
}

// ===== the parent ===========================================================

/// Run case `i` of `suite` in a child, on input `input`.
fn spawn(suite: &str, i: usize, input: &[u8]) -> End {
    let mut cmd = Command::new(env::current_exe().unwrap());
    cmd.env(CHILD, format!("{suite} {i}"));
    run(cmd, input)
}

/// Run `cmd` on input `input`, for `CASE_TIME` at most.
fn run(mut cmd: Command, input: &[u8]) -> End {
    let mut child = cmd
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    // the child may end before it reads all of its input
    let _ = child.stdin.take().unwrap().write_all(input);
    let read_all = |mut r: Box<dyn Read + Send>| {
        thread::spawn(move || {
            let mut v = vec![];
            r.read_to_end(&mut v).unwrap();
            v
        })
    };
    let out = read_all(Box::new(child.stdout.take().unwrap()));
    let err = read_all(Box::new(child.stderr.take().unwrap()));
    let deadline = Instant::now() + CASE_TIME;
    let (code, killed) = loop {
        if let Some(s) = child.try_wait().unwrap() {
            break (s.code(), false);
        }
        if Instant::now() > deadline {
            child.kill().unwrap();
            child.wait().unwrap();
            break (None, true);
        }
        thread::sleep(Duration::from_millis(1));
    };
    let mut err = err.join().unwrap();
    if killed {
        write!(err, "(killed after {CASE_TIME:?})").unwrap();
    }
    End {
        code,
        out: out.join().unwrap(),
        err,
    }
}

/// How many cases of a suite end in each way.
#[derive(Default)]
struct Count {
    ret: usize,
    fault: usize,
    exit: usize,
    oom: usize,
    out_of_fuel: usize,
    differ: usize,
}

/// Run the cases of `suite` on both sides, compare them, and count them.
fn check(suite: &str, n: usize) -> Count {
    let mut count = Count::default();
    let mut want = vec![];
    for i in 0..n {
        let c = case(suite, i);
        let Some((kind, end)) = expect(&c) else {
            count.out_of_fuel += 1;
            continue;
        };
        match kind {
            Kind::Ret => count.ret += 1,
            Kind::Fault => count.fault += 1,
            Kind::Exit => count.exit += 1,
            Kind::OutOfMemory => count.oom += 1,
        }
        want.push((i, c.input, end));
    }
    let todo = Mutex::new(want.iter());
    let bad = Mutex::new(vec![]);
    let workers = thread::available_parallelism().map_or(2, |n| n.get());
    thread::scope(|s| {
        for _ in 0..workers.clamp(1, 8) {
            s.spawn(|| {
                loop {
                    let Some((i, input, end)) = todo.lock().unwrap().next()
                    else {
                        break;
                    };
                    let got = match suite {
                        EXE => run_exe(suite, *i, input),
                        SPIM => run_spim(suite, *i, input),
                        _ => spawn(suite, *i, input),
                    };
                    if got != *end {
                        bad.lock().unwrap().push((*i, end, got));
                    }
                }
            });
        }
    });
    let mut bad = bad.into_inner().unwrap();
    bad.sort_by_key(|b| b.0);
    count.differ = bad.len();
    for (i, want, got) in bad.iter().take(3) {
        println!("{suite} case {i}\n  want {want:?}\n  got  {got:?}");
    }
    count
}

/// Print case `spec` (`<suite> <i>`): its LIR, its module, and how the
/// interpreter ends it.
fn print_case(spec: &str) {
    let (suite, i) = spec.split_once(' ').unwrap();
    let c = case(suite, i.parse().unwrap());
    println!("{:?}, default<O2>: {}", c.m, c.opt);
    println!(
        "input {:?}, cap {}",
        c.input.escape_ascii().to_string(),
        c.cap
    );
    println!("main: {:#?}", c.lp.main.blocks);
    for (k, f) in c.lp.funs.iter().enumerate() {
        println!("function {k}: {f:#?}");
    }
    let cx = Context::create();
    let module = emit(&cx, &c.lp, c.m.width, "case").unwrap();
    println!("{}", module.print_to_string().to_string());
    println!("the interpreter: {:?}", expect(&c));
    if suite == EXE {
        match build_exe(&c, &format!("{suite}-{i}")) {
            Ok(exe) => println!("the executable: {}", exe.display()),
            Err(e) => println!("no executable: {e}"),
        }
    }
    if suite == SPIM {
        match build_spim(&c, &format!("{suite}-{i}")) {
            Ok((file, options)) => {
                let (file, options) = (file.display(), options.join(" "));
                println!("the file for SPIM: {file}, with {options}")
            }
            Err(e) => println!("no file for SPIM: {e}"),
        }
    }
}

fn main() {
    if let Ok(spec) = env::var(CHILD) {
        child(&spec);
    }
    // `link` must not pass `LIBRARY_PATH` on to the linker
    let bad = tmp().join("bad-libs");
    fs::create_dir_all(&bad).unwrap();
    fs::write(bad.join("libSystem.tbd"), "not a library\n").unwrap();
    // Safety: no other thread runs yet.
    unsafe { env::set_var("LIBRARY_PATH", &bad) };
    if let Ok(spec) = env::var("RT_CASE") {
        return print_case(&spec);
    }
    // the runtime's functions have symbols of their own
    let mut names = RT.map(rt_symbol).to_vec();
    names.push(FAULT);
    names.sort();
    names.dedup();
    assert_eq!(names.len(), RT.len() + 1);
    // `cargo test -- <suite>...` runs only those suites
    let picked: Vec<String> = env::args()
        .skip(1)
        .filter(|a| !a.starts_with('-'))
        .collect();
    let mut failed = false;
    let mut all = Count::default();
    for (suite, n) in SUITES {
        if !picked.is_empty() && !picked.iter().any(|p| p == suite) {
            continue;
        }
        if suite == SPIM && !spim_installed() {
            println!("spim: left out, since `spim` is not on the PATH");
            continue;
        }
        let t = Instant::now();
        let k = check(suite, n);
        println!(
            "{suite}: {} differ; {} ret, {} fault, {} exit, {} out of \
             memory, {} out of fuel ({:.1?})",
            k.differ,
            k.ret,
            k.fault,
            k.exit,
            k.oom,
            k.out_of_fuel,
            t.elapsed()
        );
        failed |= k.differ > 0;
        all.ret += k.ret;
        all.fault += k.fault;
        all.exit += k.exit;
        all.oom += k.oom;
    }
    // each way to end is compared, when all the suites run
    let ends = [all.ret, all.fault, all.exit, all.oom];
    if picked.is_empty() && ends.iter().any(|&k| k < 5) {
        println!("too few cases end in some way: {ends:?}");
        failed = true;
    }
    if failed {
        process::exit(1);
    }
}
