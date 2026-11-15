//! What the differential tests of native code share: the harness around a
//! random statement, the module of a case for LLVM's JIT, and the test's
//! blocks in native memory.

use inkwell::OptimizationLevel;
use inkwell::context::Context;
use inkwell::execution_engine::ExecutionEngine;
use inkwell::module::{Linkage, Module};
use inkwell::passes::PassBuilderOptions;
use inkwell::targets::{
    CodeModel, InitializationConfig, RelocMode, Target, TargetMachine,
};
use tiger_codegen::{emit, fun_symbol};
use tiger_opt::compile::LProg;
use tiger_opt::ir::{Addr, Arg, Dst, Exp, Fun, PExp, Stm};
use tiger_opt::sem::{Mode, Width};
use tiger_testkit::random::{LITS, seq};
use tiger_testkit::state::{Obj, V, block_addr, layout, literal};

/// The harness: four `i64`, then five `ptr`.
pub type HarnessFn =
    unsafe extern "C" fn(i64, i64, i64, i64, u64, u64, u64, u64, u64) -> i64;

/// The harness: a function of temporaries 0 to 3 and pointer temporaries
/// 0 to 3, which runs `body`. Then it stores the temporaries in the
/// block that pointer temporary 4 points to, and returns temporary 0.
pub fn harness(body: Stm) -> Fun {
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
pub fn literal_fun(k: u32) -> Fun {
    Fun {
        params: vec![],
        body: Stm::Nop,
        result: Arg::Ptr(PExp::Str(k)),
    }
}

/// The block for the harness's temporaries: four integers, then four
/// pointers.
pub fn out_block() -> Obj {
    let words = [V::I(0); 4].into_iter().chain([V::P(0); 4]).collect();
    Obj {
        array: false,
        words,
    }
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

/// The module of `lp` for this machine, after `default<O2>` if `opt`, and
/// LLVM's JIT on it. Functions `keep` are external, so that the JIT finds
/// them. The caller maps the runtime's functions before it calls one.
pub fn jit<'cx>(
    cx: &'cx Context,
    lp: &LProg,
    keep: &[usize],
    opt: bool,
) -> (Module<'cx>, ExecutionEngine<'cx>) {
    let module = emit(cx, lp, Width::W64, "case").unwrap();
    let tm = host_machine();
    module.set_triple(&tm.get_triple());
    module.set_data_layout(&tm.get_target_data().get_data_layout());
    for &k in keep {
        let f = module.get_function(&fun_symbol(k)).unwrap();
        f.set_linkage(Linkage::External);
    }
    if opt {
        let opts = PassBuilderOptions::create();
        module.run_passes("default<O2>", &tm, opts).unwrap();
    }
    let ee = module
        .create_jit_execution_engine(OptimizationLevel::None)
        .unwrap();
    (module, ee)
}

/// The addresses of the literals in the native run, from functions `lits`
/// to `lits + 2`. Each literal is aligned to a word, and holds its length,
/// then its characters.
pub fn literal_addrs(ee: &ExecutionEngine, lits: usize) -> Vec<u64> {
    let lit = |k: usize| {
        let name = fun_symbol(lits + k);
        // Safety: the function returns a `ptr`.
        let f =
            unsafe { ee.get_function::<unsafe extern "C" fn() -> u64>(&name) };
        unsafe { f.unwrap().call() }
    };
    let addrs: Vec<u64> = (0..3).map(lit).collect();
    for (k, &a) in addrs.iter().enumerate() {
        assert_eq!(a % 8, 0, "literal {k} is aligned to a word");
        // Safety: `a` is the address of a literal of the module.
        let len = unsafe { (a as *const u64).read() } as usize;
        let s =
            unsafe { std::slice::from_raw_parts((a + 8) as *const u8, len) };
        assert_eq!(s, LITS[k], "literal {k}");
    }
    addrs
}

/// The test's blocks in native memory, laid out as in the interpreter's
/// state, but with each pointer word the native address of the object.
pub struct Blocks {
    /// The words of the blocks. Only the addresses below reach them.
    _mem: Vec<Vec<u64>>,
    addrs: Vec<*mut u64>,
    /// Which words of each block are pointers.
    ptrs: Vec<Vec<bool>>,
    /// The addresses of the literals.
    lits: Vec<u64>,
}

impl Blocks {
    /// Lay out `blocks` in native memory, where the literals are at
    /// `lits`.
    pub fn place(blocks: &[Obj], lits: Vec<u64>, m: Mode) -> Blocks {
        let mut mem: Vec<Vec<u64>> = blocks
            .iter()
            .map(|o| {
                let bytes = layout(o, m);
                let words = bytes.chunks(8);
                words
                    .map(|w| u64::from_le_bytes(w.try_into().unwrap()))
                    .collect()
            })
            .collect();
        let addrs = mem.iter_mut().map(|w| w.as_mut_ptr()).collect();
        let ptrs = blocks
            .iter()
            .map(|o| {
                let header = o.array.then_some(false);
                let words = o.words.iter().map(|v| matches!(v, V::P(_)));
                header.into_iter().chain(words).collect()
            })
            .collect();
        let b = Blocks {
            _mem: mem,
            addrs,
            ptrs,
            lits,
        };
        for (j, ptrs) in b.ptrs.iter().enumerate() {
            for (k, &p) in ptrs.iter().enumerate() {
                if p {
                    // Safety: word `k` is in block `j`.
                    unsafe {
                        let w = b.addrs[j].add(k);
                        w.write(b.native(w.read()));
                    }
                }
            }
        }
        b
    }

    /// The native address of block `j`.
    pub fn addr(&self, j: usize) -> u64 {
        self.addrs[j] as u64
    }

    /// The native address of the object at address `a` of the
    /// interpreter's state: `nil`, a literal or a block of the test.
    pub fn native(&self, a: u64) -> u64 {
        if a == 0 {
            0
        } else if let Some(k) = (0..3).find(|&k| literal(k) == a) {
            self.lits[k as usize]
        } else {
            let n = self.addrs.len();
            let j = (0..n).find(|&j| block_addr(j as u64) == a);
            self.addr(j.expect("an address of the state"))
        }
    }

    /// The address in the interpreter's state of the object at native
    /// address `a`, if it is `nil`, a literal or a block of the test.
    pub fn back(&self, a: u64) -> Option<u64> {
        if a == 0 {
            return Some(0);
        }
        if let Some(k) = self.lits.iter().position(|&l| l == a) {
            return Some(literal(k as u32));
        }
        let j = self.addrs.iter().position(|&p| p as u64 == a)?;
        Some(block_addr(j as u64))
    }

    /// The words of the blocks now, with each native address of `nil`, a
    /// literal or a block of the test changed back.
    #[allow(dead_code, reason = "each test compiles this module; one reads")]
    pub fn words(&self) -> Vec<Vec<u64>> {
        let block = |(p, ptrs): (&*mut u64, &Vec<bool>)| {
            let word = |(k, ptr): (usize, &bool)| {
                // Safety: the block lives as long as `self`.
                let w = unsafe { p.add(k).read() };
                if *ptr { self.back(w).unwrap_or(w) } else { w }
            };
            ptrs.iter().enumerate().map(word).collect()
        };
        self.addrs.iter().zip(&self.ptrs).map(block).collect()
    }
}
