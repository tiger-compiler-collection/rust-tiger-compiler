//! Differential tests of the emitter on programs that do not call the
//! runtime. The LIR interpreter of `tiger-testkit` runs each program. LLVM's
//! JIT runs the native code of the emitted module. The two runs must end in
//! the same way, with the same words in memory.
//!
//! A fault ends a native run in the error handler, which does not return.
//! So the native runs take place in child processes. A child is this test
//! binary, started again with `TIGER_JIT` set to run only the test `child`.
//! It prints one line for each case that it runs.
//!
//! Most cases call a harness function on a start state: four integers, four
//! pointers and the blocks of the test. At its end, the harness stores its
//! temporaries in the last block. The JIT makes code for this machine only,
//! so all cases have 64-bit words. Half of the cases go through LLVM's
//! `default<O2>` before the JIT.

use std::cell::RefCell;
use std::collections::{BTreeMap, HashMap};
use std::io::{Read, Write};
use std::process::{Command, Stdio};
use std::sync::Mutex;
use std::time::{Duration, Instant};
use std::{env, thread};

use inkwell::OptimizationLevel;
use inkwell::context::Context;
use inkwell::module::Linkage;
use inkwell::passes::PassBuilderOptions;
use inkwell::targets::{
    CodeModel, InitializationConfig, RelocMode, Target, TargetMachine,
};
use tiger_codegen::{FAULT, MAIN, emit, fault_code, fun_symbol};
use tiger_opt::compile::{LProg, compile};
use tiger_opt::ir::{Addr, Arg, Dst, Exp, Fun, PExp, Prog, Stm};
use tiger_opt::lir::{LArg, LDst, Opd};
use tiger_opt::sem::{Fault, Mode, Width};
use tiger_testkit::lir::{GraphEnd, read_bytes, run_graph, run_lprog};
use tiger_testkit::random::*;
use tiger_testkit::state::{Obj, V, block_addr, layout, literal, read, start};

/// The jumps and calls that the interpreter makes before it stops a case.
/// The tests leave out a case that does not end in time.
const FUEL: u64 = 20_000;

/// The variable that tells a child which cases to run.
const CHILD: &str = "TIGER_JIT";

/// The faults in the order of their codes.
const FAULTS: [Fault; 7] = [
    Fault::DivByZero,
    Fault::Overflow,
    Fault::Nil,
    Fault::Bounds,
    Fault::ChrRange,
    Fault::SubstringRange,
    Fault::NegativeSize,
];

// ===== cases ================================================================

struct Case {
    m: Mode,
    lp: LProg,
    /// Run `default<O2>` on the module before the JIT.
    opt: bool,
    run: Run,
}

enum Run {
    /// `tiger_main()`.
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
    },
}

/// How a run ends, and the words of the test's blocks then. A pointer
/// word holds an address of the interpreter's state.
#[derive(Debug, PartialEq)]
enum End {
    Ret(i64),
    Fault(Fault),
}

#[derive(Debug, PartialEq)]
struct Seen {
    end: End,
    blocks: Vec<Vec<u64>>,
}

/// The harness: a function of temporaries 0 to 3 and pointer temporaries
/// 0 to 3, which runs `body`. Then it stores the temporaries in the
/// block that pointer temporary 4 points to, and returns temporary 0.
fn harness(body: Stm) -> Fun {
    let out = || PExp::Temp(4);
    let mut s = body;
    for k in 0..4 {
        let int = Arg::Int(Exp::Temp(k));
        s = seq(s, Stm::Store(Addr::Field(out(), k), int));
        let ptr = Arg::Ptr(PExp::Temp(k));
        s = seq(s, Stm::Store(Addr::Field(out(), 4 + k), ptr));
    }
    Fun {
        params: (0..4).map(Dst::Int).chain((0..5).map(Dst::Ptr)).collect(),
        body: s,
        result: Arg::Int(Exp::Temp(0)),
    }
}

/// A function that returns string literal `k`: the native run uses it to
/// find the address of the literal.
fn literal_fun(k: u32) -> Fun {
    Fun {
        params: vec![],
        body: Stm::Nop,
        result: Arg::Ptr(PExp::Str(k)),
    }
}

/// The block for the harness's temporaries: four integers, then four
/// pointers.
fn out_block() -> Obj {
    let words = [V::I(0); 4].into_iter().chain([V::P(0); 4]).collect();
    Obj {
        array: false,
        words,
    }
}

/// `s` without its calls of the runtime.
fn strip(s: Stm) -> Stm {
    match s {
        Stm::RtCall(..) => Stm::Nop,
        Stm::Seq(a, b) => seq(strip(*a), strip(*b)),
        Stm::If(c, a, b) => {
            Stm::If(c, Box::new(strip(*a)), Box::new(strip(*b)))
        }
        Stm::While(c, b) => Stm::While(c, Box::new(strip(*b))),
        s => s,
    }
}

fn strip_fun(f: Fun) -> Fun {
    Fun {
        body: strip(f.body),
        ..f
    }
}

/// Case `i` of a suite:
/// - `flow`: integers, pointer equality and control flow;
/// - `heap`: loads and stores in records and arrays;
/// - `calls`: calls of Tiger functions, from the harness;
/// - `main`: calls of Tiger functions, from `tiger_main`.
fn case(suite: &str, i: usize) -> Case {
    let seed = match suite {
        "flow" => 1,
        "heap" => 2,
        "calls" => 3,
        _ => 4,
    };
    let mut r =
        Rng((seed << 32 | i as u64).wrapping_mul(0x9e37_79b9_7f4a_7c15) | 1);
    let m = MODES[i % 2];
    let opt = i / 2 % 2 == 1;
    let passes = gen_passes(&mut r);
    let strs: Vec<Vec<u8>> = LITS.iter().map(|s| s.to_vec()).collect();
    let (funs, body, init, mut blocks) = match suite {
        "flow" => {
            let body = strip(gen_flow(&mut r, 4, 0));
            (vec![], body, gen_init(&mut r, m), vec![])
        }
        "heap" => {
            let body = gen_mstm(&mut r, 4);
            let init = gen_heap_init(&mut r, m);
            let blocks = (0..5).map(|j| init.mem[&block_addr(j)].clone());
            let blocks = blocks.collect();
            (vec![], body, init, blocks)
        }
        "calls" => {
            let (p, _) = gen_fprog(&mut r);
            let funs = p.funs.into_iter().map(strip_fun).collect();
            (funs, strip(p.main), gen_str_init(&mut r, m), vec![])
        }
        _ => {
            let (p, _) = gen_source(&mut r);
            let funs = p.funs.into_iter().map(strip_fun).collect();
            let main = strip(p.main);
            let lp = compile(&passes, Prog { strs, funs, main }, m);
            let lp = lp.expect("compiles");
            return Case {
                m,
                lp,
                opt,
                run: Run::Main,
            };
        }
    };
    blocks.push(out_block());
    let mut funs: Vec<Fun> = funs;
    let h = funs.len();
    funs.push(harness(body));
    funs.extend((0..3).map(literal_fun));
    let prog = Prog {
        strs,
        funs,
        main: Stm::Nop,
    };
    let lp = compile(&passes, prog, m).expect("compiles");
    let ints = [0, 1, 2, 3].map(|t| init.regs[&t]);
    let ptrs = [0, 1, 2, 3].map(|x| init.ptrs[&x]);
    let run = Run::Harness {
        h,
        lits: h + 1,
        ints,
        ptrs,
        blocks,
    };
    Case { m, lp, opt, run }
}

// ===== the interpreter ======================================================

/// What the interpreter sees. `None` if the case does not end in time.
fn expect(c: &Case) -> Option<Seen> {
    let m = c.m;
    let mut st = start(&c.lp.strs, &[], m);
    let Run::Harness {
        h,
        ints,
        ptrs,
        blocks,
        ..
    } = &c.run
    else {
        let end = match run_lprog(&c.lp, &mut st, FUEL, m) {
            GraphEnd::Ret => End::Ret(0),
            GraphEnd::Fault(f) => End::Fault(f),
            GraphEnd::Timeout => return None,
            e => panic!("the interpreter ends in {e:?}"),
        };
        return Some(Seen {
            end,
            blocks: vec![],
        });
    };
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
    let end = match run_graph(&c.lp.funs, &f.blocks, &mut st, FUEL, m) {
        GraphEnd::Ret => match f.result {
            LArg::Int(Opd::Reg(r)) => End::Ret(read(&st, r, m) as i64),
            LArg::Int(Opd::Imm(v)) => End::Ret(v),
            LArg::Ptr(_) => panic!("a pointer result"),
        },
        GraphEnd::Fault(f) => End::Fault(f),
        GraphEnd::Timeout => return None,
        e => panic!("the interpreter ends in {e:?}"),
    };
    let words = |j: usize| {
        let b = block_addr(j as u64);
        let n = st.bytes[&b].len() / 8;
        (0..n).map(|k| read_bytes(&st, b, 8 * k, m)).collect()
    };
    Some(Seen {
        end,
        blocks: (0..blocks.len()).map(words).collect(),
    })
}

// ===== the native run (in a child) ==========================================

/// The blocks of the native run, which the error handler reads.
struct Probe {
    case: usize,
    /// The words of each block, and which of them are pointers.
    blocks: Vec<(*mut u64, Vec<bool>)>,
    /// The addresses of the literals.
    lits: Vec<u64>,
}

thread_local! {
    static PROBE: RefCell<Option<Probe>> = const { RefCell::new(None) };
}

impl Probe {
    /// The words of the blocks now, with each native address changed to
    /// the address of the same object in the interpreter's state.
    fn words(&self) -> Vec<Vec<u64>> {
        let back = |a: u64| {
            if a == 0 {
                return 0;
            }
            if let Some(k) = self.lits.iter().position(|&l| l == a) {
                return literal(k as u32);
            }
            match self.blocks.iter().position(|(p, _)| *p as u64 == a) {
                Some(j) => block_addr(j as u64),
                None => a,
            }
        };
        let block = |(p, ptrs): &(*mut u64, Vec<bool>)| {
            let word = |(k, ptr): (usize, &bool)| {
                // Safety: the block lives until the child ends.
                let w = unsafe { p.add(k).read() };
                if *ptr { back(w) } else { w }
            };
            ptrs.iter().enumerate().map(word).collect()
        };
        self.blocks.iter().map(block).collect()
    }
}

fn report(case: usize, seen: &Seen) {
    let mut out = std::io::stdout().lock();
    writeln!(out, "@@ {case} {seen:?}").unwrap();
    out.flush().unwrap();
}

/// The error handler of the native runs: report the fault and the blocks,
/// and end the child.
extern "C" fn on_fault(code: i32) -> ! {
    PROBE.with(|p| {
        let p = p.borrow();
        let p = p.as_ref().expect("a case is running");
        let end = End::Fault(FAULTS[code as usize]);
        let blocks = p.words();
        report(p.case, &Seen { end, blocks });
    });
    std::process::exit(0)
}

fn host_machine() -> TargetMachine {
    Target::initialize_native(&InitializationConfig::default()).unwrap();
    let triple = TargetMachine::get_default_triple();
    let target = Target::from_triple(&triple).unwrap();
    let cpu = TargetMachine::get_host_cpu_name().to_string();
    let features = TargetMachine::get_host_cpu_features().to_string();
    target
        .create_target_machine(
            &triple,
            &cpu,
            &features,
            OptimizationLevel::Default,
            RelocMode::Default,
            CodeModel::JITDefault,
        )
        .unwrap()
}

type HarnessFn =
    unsafe extern "C" fn(i64, i64, i64, i64, u64, u64, u64, u64, u64) -> i64;

/// Run case `i` natively, and report what it does.
fn native(i: usize, c: &Case) {
    let cx = Context::create();
    let module = emit(&cx, &c.lp, Width::W64, "case").unwrap();
    let tm = host_machine();
    module.set_triple(&tm.get_triple());
    module.set_data_layout(&tm.get_target_data().get_data_layout());
    if let Run::Harness { h, lits, .. } = c.run {
        for k in [h, lits, lits + 1, lits + 2] {
            let f = module.get_function(&fun_symbol(k)).unwrap();
            f.set_linkage(Linkage::External);
        }
    }
    if c.opt {
        let opts = PassBuilderOptions::create();
        module.run_passes("default<O2>", &tm, opts).unwrap();
    }
    let ee = module
        .create_jit_execution_engine(OptimizationLevel::None)
        .unwrap();
    if let Some(f) = module.get_function(FAULT) {
        ee.add_global_mapping(&f, on_fault as *const () as usize);
    }
    let Run::Harness {
        h,
        lits,
        ints,
        ptrs,
        blocks,
    } = &c.run
    else {
        PROBE.set(Some(Probe {
            case: i,
            blocks: vec![],
            lits: vec![],
        }));
        // Safety: `tiger_main` has this type.
        let main = unsafe { ee.get_function::<unsafe extern "C" fn()>(MAIN) };
        unsafe { main.unwrap().call() };
        let end = End::Ret(0);
        return report(
            i,
            &Seen {
                end,
                blocks: vec![],
            },
        );
    };
    // the literals: a length word, then the characters
    let lit = |k: usize| {
        let name = fun_symbol(lits + k);
        // Safety: the function returns a `ptr`.
        let f =
            unsafe { ee.get_function::<unsafe extern "C" fn() -> u64>(&name) };
        unsafe { f.unwrap().call() }
    };
    let lit_addrs: Vec<u64> = (0..3).map(lit).collect();
    for (k, &a) in lit_addrs.iter().enumerate() {
        assert_eq!(a % 8, 0, "literal {k} is aligned to a word");
        // Safety: `a` is the address of a literal of the module.
        let len = unsafe { (a as *const u64).read() } as usize;
        let s =
            unsafe { std::slice::from_raw_parts((a + 8) as *const u8, len) };
        assert_eq!(s, LITS[k], "literal {k}");
    }
    // the blocks in native memory, which live until the child ends
    let mut mem: Vec<Vec<u64>> = blocks
        .iter()
        .map(|o| {
            let bytes = layout(o, c.m);
            let words = bytes.chunks(8);
            words
                .map(|w| u64::from_le_bytes(w.try_into().unwrap()))
                .collect()
        })
        .collect();
    let addrs: Vec<*mut u64> = mem.iter_mut().map(|w| w.as_mut_ptr()).collect();
    let native = |a: u64| {
        if a == 0 {
            0
        } else if let Some(k) = (0..3).find(|&k| literal(k) == a) {
            lit_addrs[k as usize]
        } else {
            let j = (0..blocks.len()).find(|&j| block_addr(j as u64) == a);
            addrs[j.expect("an address of the state")] as u64
        }
    };
    let mut probe = Vec::new();
    for (j, o) in blocks.iter().enumerate() {
        let header = o.array.then_some(false);
        let words = o.words.iter().map(|v| matches!(v, V::P(_)));
        let ptrs: Vec<bool> = header.into_iter().chain(words).collect();
        for (k, &p) in ptrs.iter().enumerate() {
            if p {
                // Safety: word `k` is in block `j`.
                unsafe { addrs[j].add(k).write(native(mem[j][k])) };
            }
        }
        probe.push((addrs[j], ptrs));
    }
    PROBE.set(Some(Probe {
        case: i,
        blocks: probe,
        lits: lit_addrs.clone(),
    }));
    // Safety: the harness has this type: four `i64`, then five `ptr`.
    let f = unsafe { ee.get_function::<HarnessFn>(&fun_symbol(*h)) };
    let [a, b, d, e] = *ints;
    let [p, q, s, t] = ptrs.map(native);
    let out = addrs[blocks.len() - 1] as u64;
    let r = unsafe { f.unwrap().call(a, b, d, e, p, q, s, t, out) };
    let words = PROBE.with(|p| p.borrow().as_ref().unwrap().words());
    report(
        i,
        &Seen {
            end: End::Ret(r),
            blocks: words,
        },
    );
    drop(mem);
}

/// The case that the child runs now, and when it began.
static RUNNING: Mutex<Option<(usize, Instant)>> = Mutex::new(None);

/// The time a case may take in a child. The interpreter ends each case
/// that the tests keep, so native code that runs longer does not end.
const CASE_TIME: Duration = Duration::from_secs(5);

/// The child: run the cases that `TIGER_JIT` names. Without it, this test
/// does nothing. A watchdog reports a case that takes too long, and ends
/// the child.
#[test]
fn child() {
    let Ok(spec) = env::var(CHILD) else {
        return;
    };
    thread::spawn(|| {
        loop {
            thread::sleep(Duration::from_millis(20));
            if let Some((i, t)) = *RUNNING.lock().unwrap()
                && t.elapsed() > CASE_TIME
            {
                let mut out = std::io::stdout().lock();
                writeln!(out, "@@ {i} NoEnd").unwrap();
                out.flush().unwrap();
                std::process::exit(0);
            }
        }
    });
    let mut words = spec.split_whitespace();
    let suite = words.next().unwrap().to_string();
    for i in words.map(|w| w.parse().unwrap()) {
        let c = case(&suite, i);
        *RUNNING.lock().unwrap() = Some((i, Instant::now()));
        native(i, &c);
    }
}

// ===== the parent ===========================================================

/// Run the cases `ids` of `suite` in a child, and collect the line of each
/// case. A child that runs too long is killed, but its watchdog normally
/// ends it first.
fn run_child(suite: &str, ids: &[usize]) -> (Vec<(usize, String)>, String) {
    let list: Vec<String> = ids.iter().map(|i| i.to_string()).collect();
    let exe = env::current_exe().unwrap();
    let mut child = Command::new(exe)
        .args(["child", "--exact", "--nocapture", "--test-threads", "1"])
        .env(CHILD, format!("{suite} {}", list.join(" ")))
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    let mut out = child.stdout.take().unwrap();
    let mut err = child.stderr.take().unwrap();
    let out = thread::spawn(move || {
        let mut s = String::new();
        out.read_to_string(&mut s).unwrap();
        s
    });
    let err = thread::spawn(move || {
        let mut s = String::new();
        err.read_to_string(&mut s).unwrap();
        s
    });
    let deadline = Instant::now() + Duration::from_secs(60);
    let status = loop {
        if let Some(s) = child.try_wait().unwrap() {
            break format!("{s}");
        }
        if Instant::now() > deadline {
            child.kill().unwrap();
            break "killed after 60 s".to_string();
        }
        thread::sleep(Duration::from_millis(2));
    };
    let lines = out.join().unwrap();
    let lines = lines.lines().filter_map(|l| {
        // libtest writes `test child ... ` before the first line
        let (i, seen) = l.split_once("@@ ")?.1.split_once(' ')?;
        Some((i.parse().unwrap(), seen.to_string()))
    });
    let why = format!("{status}\n{}", err.join().unwrap());
    (lines.collect(), why)
}

/// Run `n` cases of `suite` on both sides and compare them. A case that
/// ends in a fault runs in a child of its own; the others share one.
/// Return how many cases end in `ret` and in a fault.
fn check(suite: &str, n: usize) -> (usize, usize) {
    let mut want = BTreeMap::new();
    let (mut rets, mut faults) = (vec![], vec![]);
    for i in 0..n {
        let Some(seen) = expect(&case(suite, i)) else {
            continue;
        };
        match seen.end {
            End::Ret(_) => rets.push(i),
            End::Fault(_) => faults.push(i),
        }
        want.insert(i, format!("{seen:?}"));
    }
    let mut runs: Vec<Vec<usize>> = faults.iter().map(|&i| vec![i]).collect();
    runs.push(rets.clone());
    let runs = Mutex::new(runs);
    let got = Mutex::new(HashMap::new());
    let workers = thread::available_parallelism().map_or(2, |n| n.get());
    thread::scope(|s| {
        for _ in 0..workers.clamp(1, 4) {
            s.spawn(|| {
                loop {
                    let Some(ids) = runs.lock().unwrap().pop() else {
                        break;
                    };
                    let (lines, why) = run_child(suite, &ids);
                    let mut got = got.lock().unwrap();
                    for &i in &ids {
                        got.insert(i, Err(why.clone()));
                    }
                    for (i, seen) in lines {
                        got.insert(i, Ok(seen));
                    }
                }
            });
        }
    });
    let got = got.into_inner().unwrap();
    let bad: Vec<String> = want
        .iter()
        .filter(|(i, w)| got.get(*i) != Some(&Ok(w.to_string())))
        .map(|(i, w)| format!("case {i}\n  want {w}\n  got  {:?}", got.get(i)))
        .collect();
    let shown = bad.iter().take(3).cloned().collect::<Vec<_>>().join("\n");
    assert!(
        bad.is_empty(),
        "{suite}: {} cases differ\n{shown}",
        bad.len()
    );
    let (r, f) = (rets.len(), faults.len());
    let out = n - want.len();
    eprintln!("{suite}: {r} end in ret, {f} in a fault, {out} out of fuel");
    (rets.len(), faults.len())
}

#[test]
fn fault_codes_are_in_the_order_of_the_faults() {
    for (k, f) in FAULTS.iter().enumerate() {
        assert_eq!(fault_code(*f), k as i32);
    }
}

#[test]
fn integers_and_control_flow_run_as_the_model_says() {
    let (rets, faults) = check("flow", 400);
    assert!(rets > 100 && faults > 50, "{rets} rets, {faults} faults");
}

#[test]
fn loads_and_stores_run_as_the_model_says() {
    let (rets, faults) = check("heap", 400);
    assert!(rets > 100 && faults > 50, "{rets} rets, {faults} faults");
}

#[test]
fn calls_run_as_the_model_says() {
    let (rets, faults) = check("calls", 300);
    assert!(rets > 100 && faults > 30, "{rets} rets, {faults} faults");
}

#[test]
fn main_runs_as_the_model_says() {
    let (rets, faults) = check("main", 200);
    assert!(rets > 50 && faults > 20, "{rets} rets, {faults} faults");
}

/// Print a case, to look into a failure: its LIR and its module. Run it
/// as `CASE="flow 12" cargo test -p tiger-codegen --test jit print_case --
/// --ignored --nocapture`.
#[test]
#[ignore]
fn print_case() {
    let spec = env::var("CASE").expect("CASE names a suite and a case");
    let (suite, i) = spec.split_once(' ').unwrap();
    let c = case(suite, i.parse().unwrap());
    println!("{:?}, default<O2>: {}", c.m, c.opt);
    println!("main: {:#?}", c.lp.main.blocks);
    for (k, f) in c.lp.funs.iter().enumerate() {
        println!("function {k}: {f:#?}");
    }
    let cx = Context::create();
    let module = emit(&cx, &c.lp, Width::W64, "case").unwrap();
    println!("{}", module.print_to_string().to_string());
}
