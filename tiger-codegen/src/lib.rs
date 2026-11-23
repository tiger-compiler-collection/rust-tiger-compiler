//! The emitter: it writes a program of LIR (`tiger_opt::lir`) as a module
//! of LLVM IR.
//!
//! The emitter is not verified, so it is part of the trusted base. Each LIR
//! instruction becomes the fixed short sequence of LLVM instructions that
//! its comment in `tiger_opt::lir` gives. The emitter does no optimisation.
//! The module `target` makes object files and executables of a module.

pub mod spim;
pub mod target;

pub use target::{
    Artifact, Target, configure, link, make, write_assembly, write_object,
};

use std::collections::HashMap;
use std::fmt;

use inkwell::attributes::{Attribute, AttributeLoc};
use inkwell::basic_block::BasicBlock as Block;
use inkwell::builder::{Builder, BuilderError};
use inkwell::context::Context;
use inkwell::intrinsics::Intrinsic;
use inkwell::module::{Linkage, Module};
use inkwell::types::{
    BasicMetadataTypeEnum, BasicType, BasicTypeEnum, IntType,
};
use inkwell::values::{
    BasicMetadataValueEnum, BasicValue, BasicValueEnum, FunctionValue,
    GlobalValue, InstructionValue, IntValue, PointerValue,
};
use inkwell::{AddressSpace, IntPredicate};

use tiger_opt::compile::LProg;
use tiger_opt::ir::{Lib, Sys};
use tiger_opt::lir::{
    Arith, BasicBlock, Instr, LArg, LDst, LRt, Opd, POpd, Pred, Reg, Term,
};
use tiger_opt::sem::{Fault, Width};

// ===== symbols ==============================================================

/// The compiled main statement. The entry of the runtime calls it.
pub const MAIN: &str = "tiger_main";

/// The error handler of the runtime. It does not return.
pub const FAULT: &str = "tiger_lib_fault";

/// The cap of the heap in bytes. The module exports it, and the entry of
/// the runtime reads it.
pub const HEAP_CAP: &str = "tiger_heap_cap";

/// The symbol of function `k` of the program.
pub fn fun_symbol(k: usize) -> String {
    format!("tiger_fn_{k}")
}

/// The symbol of a function of the runtime.
pub fn rt_symbol(f: LRt) -> &'static str {
    match f {
        LRt::Sys(Sys::Print) => "tiger_lib_print",
        LRt::Sys(Sys::Flush) => "tiger_lib_flush",
        LRt::Sys(Sys::Getchar) => "tiger_lib_getchar",
        LRt::Sys(Sys::Exit) => "tiger_lib_exit",
        LRt::Lib(Lib::Ord) => "tiger_lib_ord",
        LRt::Lib(Lib::Chr) => "tiger_lib_chr",
        LRt::Lib(Lib::Size) => "tiger_lib_size",
        LRt::Lib(Lib::Substring) => "tiger_lib_substring",
        LRt::Lib(Lib::Concat) => "tiger_lib_concat",
        LRt::Lib(Lib::Not) => "tiger_lib_not",
        LRt::Lib(Lib::StringEq) => "tiger_lib_string_eq",
        LRt::Lib(Lib::StringCmp) => "tiger_lib_string_cmp",
        LRt::AllocRecord => "tiger_lib_alloc_record",
        LRt::InitArray => "tiger_lib_init_array",
        LRt::InitArrayPtr => "tiger_lib_init_array_ptr",
    }
}

/// The code that the error handler gets for a fault: the position of the
/// fault in the declaration of `Fault`.
pub fn fault_code(f: Fault) -> i32 {
    match f {
        Fault::DivByZero => 0,
        Fault::Overflow => 1,
        Fault::Nil => 2,
        Fault::Bounds => 3,
        Fault::ChrRange => 4,
        Fault::SubstringRange => 5,
        Fault::NegativeSize => 6,
    }
}

// ===== errors ===============================================================

/// Why the emitter stops.
#[derive(Debug)]
pub enum Error {
    /// The program is not well-formed: it names a block, a function or a
    /// literal that does not exist, or an operand has the wrong sort.
    Malformed(String),
    /// The LLVM builder failed.
    Builder(BuilderError),
    /// The LLVM verifier rejects the module.
    Verify(String),
    /// The cap of the heap is negative, or not below `2^(W-1)` bytes, or
    /// it needs more memory than SPIM has.
    HeapCap(i64),
    /// LLVM has no machine for the target, or cannot write the output.
    Target(String),
    /// The linker fails, or there is none for the target.
    Link(String),
    /// LLVM's assembly has what the file for SPIM cannot take (`spim`).
    Spim(String),
}

impl From<BuilderError> for Error {
    fn from(e: BuilderError) -> Error {
        Error::Builder(e)
    }
}

impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        match self {
            Error::Malformed(m) => write!(f, "malformed LIR: {m}"),
            Error::Builder(e) => write!(f, "LLVM builder: {e}"),
            Error::Verify(m) => write!(f, "LLVM verifier: {m}"),
            Error::HeapCap(c) => {
                write!(f, "a heap cap of {c} bytes is out of range")
            }
            Error::Target(m) => write!(f, "LLVM target: {m}"),
            Error::Link(m) => write!(f, "link: {m}"),
            Error::Spim(m) => write!(f, "assembly for SPIM: {m}"),
        }
    }
}

impl std::error::Error for Error {}

fn malformed<T>(what: String) -> Result<T, Error> {
    Err(Error::Malformed(what))
}

// ===== sorts ================================================================

/// The two sorts of values: `iW` and `ptr`.
#[derive(Clone, Copy, Debug, PartialEq)]
enum Sort {
    Int,
    Ptr,
}

fn arg_sort(a: &LArg) -> Sort {
    match a {
        LArg::Int(_) => Sort::Int,
        LArg::Ptr(_) => Sort::Ptr,
    }
}

fn dst_sort(d: &LDst) -> Sort {
    match d {
        LDst::Int(_) => Sort::Int,
        LDst::Ptr(_) => Sort::Ptr,
    }
}

/// The parameters and the result of a function of the runtime, as
/// `RUNTIME_SPEC.md` declares them.
fn rt_sig(f: LRt) -> (Vec<Sort>, Option<Sort>) {
    use Sort::*;
    match f {
        LRt::Sys(Sys::Print) => (vec![Ptr], None),
        LRt::Sys(Sys::Flush) => (vec![], None),
        LRt::Sys(Sys::Getchar) => (vec![], Some(Ptr)),
        LRt::Sys(Sys::Exit) => (vec![Int], None),
        LRt::Lib(Lib::Ord) => (vec![Ptr], Some(Int)),
        LRt::Lib(Lib::Chr) => (vec![Int], Some(Ptr)),
        LRt::Lib(Lib::Size) => (vec![Ptr], Some(Int)),
        LRt::Lib(Lib::Substring) => (vec![Ptr, Int, Int], Some(Ptr)),
        LRt::Lib(Lib::Concat) => (vec![Ptr, Ptr], Some(Ptr)),
        LRt::Lib(Lib::Not) => (vec![Int], Some(Int)),
        LRt::Lib(Lib::StringEq) => (vec![Ptr, Ptr], Some(Int)),
        LRt::Lib(Lib::StringCmp) => (vec![Ptr, Ptr], Some(Int)),
        LRt::AllocRecord => (vec![Int], Some(Ptr)),
        LRt::InitArray => (vec![Int, Int], Some(Ptr)),
        LRt::InitArrayPtr => (vec![Int, Ptr], Some(Ptr)),
    }
}

// ===== the emitter ==========================================================

/// Emit `lp` as a module of LLVM IR for words of `w` bits, and verify the
/// module.
///
/// The module has:
/// - each string literal as a private constant, laid out as the runtime
///   lays out a string: a length word, then the characters;
/// - each function `k` as `tiger_fn_k`, with internal linkage;
/// - the main statement as `void tiger_main()`;
/// - a declaration of each runtime function that the code calls.
///
/// The module has no target triple, no data layout and no cap of the heap.
/// The caller sets them for its target ([`configure`], [`add_heap_cap`]).
pub fn emit<'ctx>(
    cx: &'ctx Context,
    lp: &LProg,
    w: Width,
    name: &str,
) -> Result<Module<'ctx>, Error> {
    let module = cx.create_module(name);
    let e = Emitter::new(cx, &module, lp, w);
    for (k, f) in lp.funs.iter().enumerate() {
        e.body(e.funs[k], &f.blocks, &f.params, Some(&f.result))?;
    }
    let main_ty = cx.void_type().fn_type(&[], false);
    let main = module.add_function(MAIN, main_ty, None);
    e.body(main, &lp.main.blocks, &[], None)?;
    module.verify().map_err(|m| Error::Verify(m.to_string()))?;
    Ok(module)
}

/// Add the cap of the heap, `cap` bytes, to `module` for words of `w`
/// bits: `@tiger_heap_cap = constant iW cap`, external and aligned to a
/// word. The cap must be at least 0 and below `2^(W-1)` bytes
/// (`RUNTIME_SPEC.md`, §6). A module gets one cap only.
pub fn add_heap_cap(module: &Module, cap: i64, w: Width) -> Result<(), Error> {
    let cx = module.get_context();
    let (int, bits, align) = match w {
        Width::W32 => (cx.i32_type(), 32, 4),
        Width::W64 => (cx.i64_type(), 64, 8),
    };
    if cap < 0 || cap >> (bits - 1) != 0 {
        return Err(Error::HeapCap(cap));
    }
    assert!(module.get_global(HEAP_CAP).is_none(), "a second heap cap");
    let g = module.add_global(int, None, HEAP_CAP);
    g.set_initializer(&int.const_int(cap as u64, false));
    g.set_constant(true);
    g.set_alignment(align);
    Ok(())
}

struct Emitter<'a, 'ctx> {
    cx: &'ctx Context,
    module: &'a Module<'ctx>,
    lp: &'a LProg,
    b: Builder<'ctx>,
    w: Width,
    /// `iW`.
    int: IntType<'ctx>,
    /// The alignment of a word, in bytes: `W / 8`.
    align: u32,
    strs: Vec<GlobalValue<'ctx>>,
    funs: Vec<FunctionValue<'ctx>>,
}

/// The state of the emitter in one function.
struct Frame<'ctx> {
    f: FunctionValue<'ctx>,
    /// The `br` at the end of the entry block. The slots go before it.
    entry_br: InstructionValue<'ctx>,
    blocks: Vec<Block<'ctx>>,
    /// The slots of the integer registers and of the pointer registers.
    ints: HashMap<Reg, PointerValue<'ctx>>,
    ptrs: HashMap<Reg, PointerValue<'ctx>>,
    /// The block that calls the error handler, for each fault code.
    faults: HashMap<i32, Block<'ctx>>,
}

impl<'a, 'ctx> Emitter<'a, 'ctx> {
    /// An emitter, with the literals and the declarations of the functions
    /// in the module.
    fn new(
        cx: &'ctx Context,
        module: &'a Module<'ctx>,
        lp: &'a LProg,
        w: Width,
    ) -> Emitter<'a, 'ctx> {
        let (int, align) = match w {
            Width::W32 => (cx.i32_type(), 4),
            Width::W64 => (cx.i64_type(), 8),
        };
        let mut e = Emitter {
            cx,
            module,
            lp,
            b: cx.create_builder(),
            w,
            int,
            align,
            strs: Vec::new(),
            funs: Vec::new(),
        };
        let strs = lp.strs.iter().enumerate();
        e.strs = strs.map(|(k, s)| e.literal(k, s)).collect();
        e.funs = (0..lp.funs.len()).map(|k| e.declare(k)).collect();
        e
    }

    fn ty(&self, s: Sort) -> BasicTypeEnum<'ctx> {
        match s {
            Sort::Int => self.int.into(),
            Sort::Ptr => self.cx.ptr_type(AddressSpace::default()).into(),
        }
    }

    /// String literal `k`: `{ iW n, [n x i8] c"..." }`, aligned to a word.
    /// It has no `unnamed_addr`: two literals with the same characters are
    /// different objects, which `PtrEq` tells apart.
    fn literal(&self, k: usize, s: &[u8]) -> GlobalValue<'ctx> {
        let len = self.int.const_int(s.len() as u64, false);
        let chars = self.cx.const_string(s, false);
        let init = self.cx.const_struct(&[len.into(), chars.into()], false);
        let name = format!("str.{k}");
        let g = self.module.add_global(init.get_type(), None, &name);
        g.set_initializer(&init);
        g.set_constant(true);
        g.set_linkage(Linkage::Private);
        g.set_alignment(self.align);
        g
    }

    /// The declaration of function `k`. Its parameters and its result have
    /// the sorts of its parameter registers and of its result operand.
    fn declare(&self, k: usize) -> FunctionValue<'ctx> {
        let f = &self.lp.funs[k];
        let params: Vec<BasicMetadataTypeEnum> = f
            .params
            .iter()
            .map(|p| self.ty(dst_sort(p)).into())
            .collect();
        let ty = self.ty(arg_sort(&f.result)).fn_type(&params, false);
        let linkage = Some(Linkage::Internal);
        self.module.add_function(&fun_symbol(k), ty, linkage)
    }

    /// The declaration of a runtime function, made at its first use.
    /// `exit` does not return.
    fn runtime(&self, f: LRt) -> FunctionValue<'ctx> {
        let name = rt_symbol(f);
        if let Some(g) = self.module.get_function(name) {
            return g;
        }
        let (params, ret) = rt_sig(f);
        let params: Vec<BasicMetadataTypeEnum> =
            params.iter().map(|s| self.ty(*s).into()).collect();
        let ty = match ret {
            Some(s) => self.ty(s).fn_type(&params, false),
            None => self.cx.void_type().fn_type(&params, false),
        };
        let g = self.module.add_function(name, ty, None);
        if matches!(f, LRt::Sys(Sys::Exit)) {
            self.no_return(g);
        }
        g
    }

    /// `void tiger_lib_fault(i32) noreturn`, made at its first use.
    fn fault_handler(&self) -> FunctionValue<'ctx> {
        if let Some(g) = self.module.get_function(FAULT) {
            return g;
        }
        let i32 = self.cx.i32_type();
        let ty = self.cx.void_type().fn_type(&[i32.into()], false);
        let g = self.module.add_function(FAULT, ty, None);
        self.no_return(g);
        g
    }

    fn no_return(&self, g: FunctionValue<'ctx>) {
        let id = Attribute::get_named_enum_kind_id("noreturn");
        let a = self.cx.create_enum_attribute(id, 0);
        g.add_attribute(AttributeLoc::Function, a);
    }

    // ----- functions --------------------------------------------------------

    /// The body of `f`: an entry block, then one LLVM block for each LIR
    /// block, split after each `Guard`. The entry block makes a slot for
    /// each register that the code uses and sets it to `0` or `null`. Then
    /// it stores the parameters in their slots, in order.
    fn body(
        &self,
        f: FunctionValue<'ctx>,
        bs: &[BasicBlock],
        params: &[LDst],
        result: Option<&LArg>,
    ) -> Result<(), Error> {
        if bs.is_empty() {
            return malformed(format!("{} has no blocks", self.name(f)));
        }
        let entry = self.cx.append_basic_block(f, "entry");
        let blocks: Vec<Block> = (0..bs.len())
            .map(|l| self.cx.append_basic_block(f, &format!("b{l}")))
            .collect();
        self.b.position_at_end(entry);
        let entry_br = self.b.build_unconditional_branch(blocks[0])?;
        let mut fr = Frame {
            f,
            entry_br,
            blocks,
            ints: HashMap::new(),
            ptrs: HashMap::new(),
            faults: HashMap::new(),
        };
        for (k, p) in params.iter().enumerate() {
            let v = f.get_nth_param(k as u32).unwrap();
            let slot = match *p {
                LDst::Int(r) => self.slot(&mut fr, Sort::Int, r)?,
                LDst::Ptr(r) => self.slot(&mut fr, Sort::Ptr, r)?,
            };
            self.b.position_before(&fr.entry_br);
            self.store(slot, v)?;
        }
        for (l, blk) in bs.iter().enumerate() {
            self.b.position_at_end(fr.blocks[l]);
            for i in &blk.instrs {
                self.instr(&mut fr, i)?;
            }
            self.term(&mut fr, &blk.term, result)?;
        }
        Ok(())
    }

    fn name(&self, f: FunctionValue<'ctx>) -> String {
        f.get_name().to_string_lossy().into_owned()
    }

    /// The slot of register `r` of sort `s`. The first use makes the slot
    /// in the entry block and sets it to `0` or `null` there.
    fn slot(
        &self,
        fr: &mut Frame<'ctx>,
        s: Sort,
        r: Reg,
    ) -> Result<PointerValue<'ctx>, Error> {
        let slots = match s {
            Sort::Int => &mut fr.ints,
            Sort::Ptr => &mut fr.ptrs,
        };
        if let Some(p) = slots.get(&r) {
            return Ok(*p);
        }
        let (name, zero): (String, BasicValueEnum) = match s {
            Sort::Int => (format!("r{r}"), self.int.const_zero().into()),
            Sort::Ptr => {
                let ptr = self.cx.ptr_type(AddressSpace::default());
                (format!("p{r}"), ptr.const_null().into())
            }
        };
        let here = self.b.get_insert_block();
        self.b.position_before(&fr.entry_br);
        let p = self.b.build_alloca(self.ty(s), &name)?;
        self.aligned(p.as_instruction().unwrap());
        self.store(p, zero)?;
        slots.insert(r, p);
        if let Some(bb) = here {
            self.b.position_at_end(bb);
        }
        Ok(p)
    }

    /// Align an `alloca`, a `load` or a `store` to a word.
    fn aligned(&self, i: InstructionValue<'ctx>) {
        i.set_alignment(self.align)
            .expect("an alloca, load or store");
    }

    fn store(
        &self,
        p: PointerValue<'ctx>,
        v: BasicValueEnum<'ctx>,
    ) -> Result<(), Error> {
        let i = self.b.build_store(p, v)?;
        self.aligned(i);
        Ok(())
    }

    fn load(
        &self,
        s: Sort,
        p: PointerValue<'ctx>,
    ) -> Result<BasicValueEnum<'ctx>, Error> {
        let v = self.b.build_load(self.ty(s), p, "")?;
        self.aligned(v.as_instruction_value().unwrap());
        Ok(v)
    }

    // ----- operands ---------------------------------------------------------

    /// An `iW` constant: `c` truncated to `W` bits.
    fn imm(&self, c: i64) -> IntValue<'ctx> {
        let c = match self.w {
            Width::W32 => c as i32 as i64,
            Width::W64 => c,
        };
        self.int.const_int(c as u64, true)
    }

    fn opd(
        &self,
        fr: &mut Frame<'ctx>,
        o: Opd,
    ) -> Result<IntValue<'ctx>, Error> {
        match o {
            Opd::Reg(r) => {
                let slot = self.slot(fr, Sort::Int, r)?;
                Ok(self.load(Sort::Int, slot)?.into_int_value())
            }
            Opd::Imm(c) => Ok(self.imm(c)),
        }
    }

    fn popd(
        &self,
        fr: &mut Frame<'ctx>,
        p: POpd,
    ) -> Result<PointerValue<'ctx>, Error> {
        match p {
            POpd::Reg(r) => {
                let slot = self.slot(fr, Sort::Ptr, r)?;
                Ok(self.load(Sort::Ptr, slot)?.into_pointer_value())
            }
            POpd::Null => {
                Ok(self.cx.ptr_type(AddressSpace::default()).const_null())
            }
            POpd::Str(k) => match self.strs.get(k as usize) {
                Some(g) => Ok(g.as_pointer_value()),
                None => malformed(format!("no string literal {k}")),
            },
        }
    }

    fn arg(
        &self,
        fr: &mut Frame<'ctx>,
        a: &LArg,
    ) -> Result<BasicValueEnum<'ctx>, Error> {
        match *a {
            LArg::Int(o) => Ok(self.opd(fr, o)?.into()),
            LArg::Ptr(p) => Ok(self.popd(fr, p)?.into()),
        }
    }

    /// The values of a call's operands, left to right.
    fn args(
        &self,
        fr: &mut Frame<'ctx>,
        args: &[LArg],
    ) -> Result<Vec<BasicMetadataValueEnum<'ctx>>, Error> {
        args.iter().map(|a| Ok(self.arg(fr, a)?.into())).collect()
    }

    fn set_int(
        &self,
        fr: &mut Frame<'ctx>,
        r: Reg,
        v: IntValue<'ctx>,
    ) -> Result<(), Error> {
        let slot = self.slot(fr, Sort::Int, r)?;
        self.store(slot, v.into())
    }

    fn set_ptr(
        &self,
        fr: &mut Frame<'ctx>,
        r: Reg,
        v: PointerValue<'ctx>,
    ) -> Result<(), Error> {
        let slot = self.slot(fr, Sort::Ptr, r)?;
        self.store(slot, v.into())
    }

    /// Store a call's result in the register `d`.
    fn set(
        &self,
        fr: &mut Frame<'ctx>,
        d: &LDst,
        v: BasicValueEnum<'ctx>,
    ) -> Result<(), Error> {
        match *d {
            LDst::Int(r) => self.set_int(fr, r, v.into_int_value()),
            LDst::Ptr(r) => self.set_ptr(fr, r, v.into_pointer_value()),
        }
    }

    /// `icmp ne iW v, 0`.
    fn nonzero(&self, v: IntValue<'ctx>) -> Result<IntValue<'ctx>, Error> {
        let zero = self.int.const_zero();
        Ok(self.b.build_int_compare(IntPredicate::NE, v, zero, "")?)
    }

    /// `zext i1 t to iW`.
    fn widen(&self, t: IntValue<'ctx>) -> Result<IntValue<'ctx>, Error> {
        Ok(self.b.build_int_z_extend(t, self.int, "")?)
    }

    /// `getelementptr inbounds i8, ptr p, iW off`.
    fn word_at(
        &self,
        fr: &mut Frame<'ctx>,
        p: POpd,
        off: Opd,
    ) -> Result<PointerValue<'ctx>, Error> {
        let p = self.popd(fr, p)?;
        let off = self.opd(fr, off)?;
        let i8 = self.cx.i8_type();
        // Safety: the call only builds the instruction. An access outside
        // the object is undefined, in LLVM as in the model.
        Ok(unsafe { self.b.build_in_bounds_gep(i8, p, &[off], "")? })
    }

    // ----- instructions -----------------------------------------------------

    fn instr(&self, fr: &mut Frame<'ctx>, i: &Instr) -> Result<(), Error> {
        let b = &self.b;
        match i {
            Instr::Mov(d, a) => {
                let v = self.opd(fr, *a)?;
                self.set_int(fr, *d, v)
            }
            Instr::Bin(op, d, a, c) => {
                let (x, y) = (self.opd(fr, *a)?, self.opd(fr, *c)?);
                let v = match op {
                    Arith::Add => b.build_int_add(x, y, "")?,
                    Arith::Sub => b.build_int_sub(x, y, "")?,
                    Arith::Mul => b.build_int_mul(x, y, "")?,
                };
                self.set_int(fr, *d, v)
            }
            Instr::BinOvf(op, d, ov, a, c) => {
                let (x, y) = (self.opd(fr, *a)?, self.opd(fr, *c)?);
                let name = match op {
                    Arith::Add => "llvm.sadd.with.overflow",
                    Arith::Sub => "llvm.ssub.with.overflow",
                    Arith::Mul => "llvm.smul.with.overflow",
                };
                let f = Intrinsic::find(name)
                    .and_then(|f| {
                        f.get_declaration(self.module, &[self.int.into()])
                    })
                    .expect("an intrinsic of LLVM");
                let pair = b
                    .build_call(f, &[x.into(), y.into()], "")?
                    .try_as_basic_value()
                    .basic()
                    .expect("a result")
                    .into_struct_value();
                let v = b.build_extract_value(pair, 0, "")?.into_int_value();
                let o = b.build_extract_value(pair, 1, "")?.into_int_value();
                let o = self.widen(o)?;
                // The flag goes last, as in the model: if the two registers
                // are the same, it gets the flag.
                self.set_int(fr, *d, v)?;
                self.set_int(fr, *ov, o)
            }
            Instr::SDiv(d, a, c) => {
                let (x, y) = (self.opd(fr, *a)?, self.opd(fr, *c)?);
                let v = b.build_int_signed_div(x, y, "")?;
                self.set_int(fr, *d, v)
            }
            Instr::Cmp(p, d, a, c) => {
                let (x, y) = (self.opd(fr, *a)?, self.opd(fr, *c)?);
                let p = match p {
                    Pred::Slt => IntPredicate::SLT,
                    Pred::Sle => IntPredicate::SLE,
                    Pred::Eq => IntPredicate::EQ,
                    Pred::Ne => IntPredicate::NE,
                };
                let t = b.build_int_compare(p, x, y, "")?;
                let v = self.widen(t)?;
                self.set_int(fr, *d, v)
            }
            Instr::Select(d, c, a, e) => {
                let c = self.opd(fr, *c)?;
                let (x, y) = (self.opd(fr, *a)?, self.opd(fr, *e)?);
                let t = self.nonzero(c)?;
                let v = b.build_select(t, x, y, "")?.into_int_value();
                self.set_int(fr, *d, v)
            }
            Instr::Guard(c, f) => {
                let c = self.opd(fr, *c)?;
                let t = self.nonzero(c)?;
                let bad = self.fault_block(fr, *f)?;
                let here = b.get_insert_block().unwrap();
                let ok = self.cx.insert_basic_block_after(here, "");
                b.build_conditional_branch(t, bad, ok)?;
                b.position_at_end(ok);
                Ok(())
            }
            Instr::PMov(d, p) => {
                let v = self.popd(fr, *p)?;
                self.set_ptr(fr, *d, v)
            }
            Instr::PtrEq(d, p, q) => {
                let (x, y) = (self.popd(fr, *p)?, self.popd(fr, *q)?);
                let t = b.build_int_compare(IntPredicate::EQ, x, y, "")?;
                let v = self.widen(t)?;
                self.set_int(fr, *d, v)
            }
            Instr::Load(d, p, off) => {
                let a = self.word_at(fr, *p, *off)?;
                let v = self.load(Sort::Int, a)?.into_int_value();
                self.set_int(fr, *d, v)
            }
            Instr::PLoad(d, p, off) => {
                let a = self.word_at(fr, *p, *off)?;
                let v = self.load(Sort::Ptr, a)?.into_pointer_value();
                self.set_ptr(fr, *d, v)
            }
            Instr::Store(p, off, v) => {
                let a = self.word_at(fr, *p, *off)?;
                let v = self.opd(fr, *v)?;
                self.store(a, v.into())
            }
            Instr::PStore(p, off, v) => {
                let a = self.word_at(fr, *p, *off)?;
                let v = self.popd(fr, *v)?;
                self.store(a, v.into())
            }
            Instr::Call(d, f, args) => {
                let (params, ret) = rt_sig(*f);
                let what = rt_symbol(*f);
                check_call(what, args, &params, d.as_ref(), ret)?;
                let vs = self.args(fr, args)?;
                let call = b.build_call(self.runtime(*f), &vs, "")?;
                match d {
                    Some(d) => {
                        let v = call.try_as_basic_value().basic().unwrap();
                        self.set(fr, d, v)
                    }
                    None => Ok(()),
                }
            }
        }
    }

    /// The block that calls the error handler with fault `f`, then reaches
    /// `unreachable`. A function has at most one for each fault.
    fn fault_block(
        &self,
        fr: &mut Frame<'ctx>,
        f: Fault,
    ) -> Result<Block<'ctx>, Error> {
        let code = fault_code(f);
        if let Some(bb) = fr.faults.get(&code) {
            return Ok(*bb);
        }
        let here = self.b.get_insert_block();
        let bb = self.cx.append_basic_block(fr.f, &format!("fault.{code}"));
        self.b.position_at_end(bb);
        let c = self.cx.i32_type().const_int(code as u64, false);
        self.b.build_call(self.fault_handler(), &[c.into()], "")?;
        self.b.build_unreachable()?;
        fr.faults.insert(code, bb);
        if let Some(h) = here {
            self.b.position_at_end(h);
        }
        Ok(bb)
    }

    // ----- terminators ------------------------------------------------------

    fn block(&self, fr: &Frame<'ctx>, l: u32) -> Result<Block<'ctx>, Error> {
        match fr.blocks.get(l as usize) {
            Some(bb) => Ok(*bb),
            None => malformed(format!("{} has no block {l}", self.name(fr.f))),
        }
    }

    fn term(
        &self,
        fr: &mut Frame<'ctx>,
        t: &Term,
        result: Option<&LArg>,
    ) -> Result<(), Error> {
        let b = &self.b;
        match t {
            Term::Br(l) => {
                b.build_unconditional_branch(self.block(fr, *l)?)?;
            }
            Term::CondBr(c, l1, l2) => {
                let c = self.opd(fr, *c)?;
                let t = self.nonzero(c)?;
                let (x, y) = (self.block(fr, *l1)?, self.block(fr, *l2)?);
                b.build_conditional_branch(t, x, y)?;
            }
            Term::Call(d, k, args, next) => {
                let Some(callee) = self.lp.funs.get(*k as usize) else {
                    return malformed(format!("no function {k}"));
                };
                let params: Vec<Sort> =
                    callee.params.iter().map(dst_sort).collect();
                let ret = Some(arg_sort(&callee.result));
                let what = fun_symbol(*k as usize);
                check_call(&what, args, &params, d.as_ref(), ret)?;
                let next = self.block(fr, *next)?;
                let vs = self.args(fr, args)?;
                let call = b.build_call(self.funs[*k as usize], &vs, "")?;
                if let Some(d) = d {
                    let v = call.try_as_basic_value().basic().unwrap();
                    self.set(fr, d, v)?;
                }
                b.build_unconditional_branch(next)?;
            }
            Term::Ret => match result {
                Some(a) => {
                    let v = self.arg(fr, a)?;
                    b.build_return(Some(&v as &dyn BasicValue))?;
                }
                None => {
                    b.build_return(None)?;
                }
            },
        }
        Ok(())
    }
}

/// A call must have operands of the sorts of the parameters. It has a
/// result register only if the function has a result, of the same sort.
fn check_call(
    what: &str,
    args: &[LArg],
    params: &[Sort],
    d: Option<&LDst>,
    ret: Option<Sort>,
) -> Result<(), Error> {
    let sorts: Vec<Sort> = args.iter().map(arg_sort).collect();
    if sorts != params {
        return malformed(format!("{what} called on {sorts:?}"));
    }
    match (d, ret) {
        (Some(d), Some(s)) if dst_sort(d) != s => {
            malformed(format!("the result of {what} in {d:?}"))
        }
        (Some(d), None) => malformed(format!("{what} has no result for {d:?}")),
        _ => Ok(()),
    }
}
