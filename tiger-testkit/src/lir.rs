//! An interpreter of LIR, written from the LLVM Language Reference, on the
//! memory of LLVM in bytes of a `State`.
//!
//! It is independent of the model in `tiger_opt::lir`: wrapping
//! `add`/`sub`/`mul`, the `*.with.overflow` intrinsics, `sdiv` and its
//! undefined cases, `icmp` on integers and on pointers, `select`,
//! `getelementptr inbounds` with `load` and `store`, `call`, `br` and
//! `ret`.

use tiger_opt::compile::LProg;
use tiger_opt::ir::Dst;
use tiger_opt::lir::{
    Arith, BasicBlock, Instr, LArg, LDst, LFun, LRt, Opd, POpd, Pred, Term,
};
use tiger_opt::sem::{Fault, Mode};

use crate::ir::assign;
use crate::runtime::{K, RtVal, Stop, decl, runtime};
use crate::state::{
    State, V, bits, block_addr, enter, layout_str, leave, literal, read,
    read_ptr, word_bytes, word_size, wrap,
};

/// How a run of straight-line code ends early.
#[derive(Debug, PartialEq)]
pub enum LlvmEnd {
    Fault(Fault),
    Exit(i128),
    OutOfMemory,
    Undefined(&'static str),
}

impl From<Stop> for LlvmEnd {
    fn from(s: Stop) -> LlvmEnd {
        match s {
            Stop::Fault(f) => LlvmEnd::Fault(f),
            Stop::Exit(c) => LlvmEnd::Exit(c),
        }
    }
}

/// The characters of the string at `p`: an object of the runtime's, its
/// length first.  The runtime reads `null` as the empty string.
fn llvm_str(st: &State, p: u64, m: Mode) -> Result<Vec<u8>, LlvmEnd> {
    if p == 0 {
        return Ok(vec![]);
    }
    let Some(o) = st.bytes.get(&p) else {
        return Err(LlvmEnd::Undefined("not a string"));
    };
    let s = word_size(m);
    let len = read_bytes(st, p, 0, m) as usize;
    if s + len != o.len() {
        return Err(LlvmEnd::Undefined("not a string"));
    }
    Ok(o[s..].to_vec())
}

/// The word that `getelementptr inbounds i8, ptr p, iW off` points to: in
/// the object at `p` (its provenance), at the offset.  A pointer is the
/// address of an object, since LIR has no pointer arithmetic.  An access
/// outside the object, or not aligned to the word size, is undefined.
fn access(
    st: &State,
    p: u64,
    off: i128,
    m: Mode,
) -> Result<(u64, usize), LlvmEnd> {
    let s = word_size(m) as i128;
    let Some(o) = st.bytes.get(&p) else {
        return Err(LlvmEnd::Undefined("no object at the pointer"));
    };
    if off < 0 || off + s > o.len() as i128 {
        return Err(LlvmEnd::Undefined("outside the object"));
    }
    if (p as i128 + off) % s != 0 {
        return Err(LlvmEnd::Undefined("misaligned"));
    }
    Ok((p, off as usize))
}

/// The `W / 8` bytes at `at` of object `b`, little-endian, unsigned.
pub fn read_bytes(st: &State, b: u64, at: usize, m: Mode) -> u64 {
    let o = &st.bytes[&b];
    (0..word_size(m)).fold(0, |v, j| v | (o[at + j] as u64) << (8 * j))
}

fn write_bytes(st: &mut State, b: u64, at: usize, v: u64, m: Mode) {
    let o = st.bytes.get_mut(&b).unwrap();
    for j in 0..word_size(m) {
        o[at + j] = (v >> (8 * j)) as u8;
    }
}

/// The runtime's allocator puts `bytes` in a new object, and returns its
/// address; out of memory if the cap does not leave room.
fn llvm_alloc(st: &mut State, bytes: Vec<u8>) -> Result<u64, LlvmEnd> {
    let size = bytes.len() as u64;
    if size > st.room {
        return Err(LlvmEnd::OutOfMemory);
    }
    st.room -= size;
    let b = st.new_block();
    st.bytes.insert(b, bytes);
    Ok(b)
}

/// `alloc_record`, `init_array` and `init_array_ptr` on the operand values
/// `vs` (as `W`-bit words): a record's words hold junk until the stores
/// that follow, at least one word; an array has its length first.
fn llvm_alloc_call(
    f: LRt,
    vs: &[u64],
    st: &mut State,
    m: Mode,
) -> Result<u64, LlvmEnd> {
    let n = wrap(vs[0] as i64 as i128, m);
    if n < 0 {
        return Err(LlvmEnd::Fault(Fault::NegativeSize));
    }
    let n = n as usize;
    let words: Vec<u64> = match f {
        LRt::AllocRecord => {
            let b = block_addr(st.next);
            (0..n.max(1))
                .map(|i| b ^ (0x9e37_79b9 * (i as u64 + 1)))
                .collect()
        }
        _ => [n as u64].into_iter().chain(vec![vs[1]; n]).collect(),
    };
    llvm_alloc(st, word_bytes(words, m))
}

/// Run straight-line instructions.
pub fn run_llvm(is: &[Instr], st: &mut State, m: Mode) -> Result<(), LlvmEnd> {
    let val = |st: &State, o: Opd| match o {
        Opd::Reg(r) => read(st, r, m),
        // an iW constant
        Opd::Imm(c) => wrap(c as i128, m),
    };
    let pval = |st: &State, o: POpd| match o {
        POpd::Reg(r) => read_ptr(st, r),
        POpd::Null => 0,
        // the address of the literal's global constant
        POpd::Str(k) => literal(k),
    };
    let min = -(1i128 << (bits(m) - 1));
    for i in is {
        match *i {
            Instr::Mov(d, a) => {
                let v = val(st, a);
                st.regs.insert(d, v as i64);
            }
            Instr::Bin(op, d, a, b) => {
                // no nsw: two's complement wrap
                let (x, y) = (val(st, a), val(st, b));
                let r = match op {
                    Arith::Add => x + y,
                    Arith::Sub => x - y,
                    Arith::Mul => x * y,
                };
                st.regs.insert(d, wrap(r, m) as i64);
            }
            Instr::BinOvf(op, d, ov, a, b) => {
                let (x, y) = (val(st, a), val(st, b));
                let r = match op {
                    Arith::Add => x + y,
                    Arith::Sub => x - y,
                    Arith::Mul => x * y,
                };
                st.regs.insert(d, wrap(r, m) as i64);
                st.regs.insert(ov, (wrap(r, m) != r) as i64);
            }
            Instr::SDiv(d, a, b) => {
                let (x, y) = (val(st, a), val(st, b));
                if y == 0 {
                    return Err(LlvmEnd::Undefined("sdiv by zero"));
                }
                if x == min && y == -1 {
                    return Err(LlvmEnd::Undefined("sdiv overflow"));
                }
                st.regs.insert(d, (x / y) as i64);
            }
            Instr::Cmp(p, d, a, b) => {
                let (x, y) = (val(st, a), val(st, b));
                let t = match p {
                    Pred::Slt => x < y,
                    Pred::Sle => x <= y,
                    Pred::Eq => x == y,
                    Pred::Ne => x != y,
                };
                st.regs.insert(d, t as i64);
            }
            Instr::Select(d, c, a, b) => {
                let v = if val(st, c) != 0 {
                    val(st, a)
                } else {
                    val(st, b)
                };
                st.regs.insert(d, v as i64);
            }
            Instr::Guard(c, f) => {
                if val(st, c) != 0 {
                    return Err(LlvmEnd::Fault(f));
                }
            }
            Instr::PMov(d, p) => {
                let v = pval(st, p);
                st.ptrs.insert(d, v);
            }
            Instr::PtrEq(d, a, b) => {
                // icmp eq ptr: the same address
                let t = pval(st, a) == pval(st, b);
                st.regs.insert(d, t as i64);
            }
            Instr::Load(d, p, off) => {
                let (b, at) = access(st, pval(st, p), val(st, off), m)?;
                let v = wrap(read_bytes(st, b, at, m) as i128, m);
                st.regs.insert(d, v as i64);
            }
            Instr::PLoad(d, p, off) => {
                let (b, at) = access(st, pval(st, p), val(st, off), m)?;
                let v = read_bytes(st, b, at, m);
                st.ptrs.insert(d, v);
            }
            Instr::Store(p, off, v) => {
                let (b, at) = access(st, pval(st, p), val(st, off), m)?;
                let x = val(st, v) as u64;
                write_bytes(st, b, at, x, m);
            }
            Instr::PStore(p, off, v) => {
                let (b, at) = access(st, pval(st, p), val(st, off), m)?;
                let x = pval(st, v);
                write_bytes(st, b, at, x, m);
            }
            Instr::Call(d, f, ref args) => {
                // the call must match the function's declaration
                let (ps, res) = decl(f);
                let kinds: Vec<K> = args
                    .iter()
                    .map(|a| match a {
                        LArg::Int(_) => K::I,
                        LArg::Ptr(_) => K::P,
                    })
                    .collect();
                let into = match d {
                    Some(LDst::Int(_)) => Some(K::I),
                    Some(LDst::Ptr(_)) => Some(K::P),
                    None => None,
                };
                if kinds != ps || (into.is_some() && into != res) {
                    return Err(LlvmEnd::Undefined("not as declared"));
                }
                if let LRt::AllocRecord | LRt::InitArray | LRt::InitArrayPtr = f
                {
                    let vs: Vec<u64> = args
                        .iter()
                        .map(|a| match *a {
                            LArg::Int(o) => val(st, o) as u64,
                            LArg::Ptr(p) => pval(st, p),
                        })
                        .collect();
                    let b = llvm_alloc_call(f, &vs, st, m)?;
                    if let Some(LDst::Ptr(r)) = d {
                        st.ptrs.insert(r, b);
                    }
                    continue;
                }
                let mut vs = Vec::new();
                for a in args {
                    vs.push(match *a {
                        LArg::Int(o) => RtVal::I(val(st, o)),
                        LArg::Ptr(p) => RtVal::S(llvm_str(st, pval(st, p), m)?),
                    });
                }
                let v = match runtime(f, &vs, st)? {
                    // the allocator: the string's length and characters
                    Some(RtVal::S(x)) => llvm_alloc(st, layout_str(&x, m))?,
                    Some(RtVal::I(i)) => i as u64,
                    None => 0,
                };
                match d {
                    Some(LDst::Int(r)) => {
                        st.regs.insert(r, v as i64);
                    }
                    Some(LDst::Ptr(r)) => {
                        st.ptrs.insert(r, v);
                    }
                    None => {}
                }
            }
        }
    }
    Ok(())
}

/// How a run of a function's blocks ends.
#[derive(Debug, PartialEq)]
pub enum GraphEnd {
    Ret,
    Fault(Fault),
    Exit(i128),
    OutOfMemory,
    Undefined(&'static str),
    Timeout,
}

/// The value of a call's operand.
fn larg_val(a: &LArg, st: &State, m: Mode) -> V {
    match *a {
        LArg::Int(Opd::Reg(r)) => V::I(read(st, r, m) as i64),
        LArg::Int(Opd::Imm(c)) => V::I(wrap(c as i128, m) as i64),
        LArg::Ptr(POpd::Reg(r)) => V::P(read_ptr(st, r)),
        LArg::Ptr(POpd::Null) => V::P(0),
        LArg::Ptr(POpd::Str(k)) => V::P(literal(k)),
    }
}

/// The blocks from block 0, the functions of the program being `lfs`, with
/// at most `fuel` jumps and calls in all, callees' included (LLVM itself
/// has no such limit); a return leaves the rest in `fuel`.  `br i1` goes
/// to its first label when the loaded value is not `0`.  A call starts with
/// no slot set but the parameters, and the caller has its own back when
/// it returns.
fn run_fn(
    lfs: &[LFun],
    bs: &[BasicBlock],
    st: &mut State,
    fuel: &mut u64,
    m: Mode,
) -> GraphEnd {
    let mut l = 0;
    loop {
        let Some(b) = bs.get(l as usize) else {
            return GraphEnd::Undefined("no such block");
        };
        match run_llvm(&b.instrs, st, m) {
            Ok(()) => {}
            Err(LlvmEnd::Fault(f)) => return GraphEnd::Fault(f),
            Err(LlvmEnd::Exit(c)) => return GraphEnd::Exit(c),
            Err(LlvmEnd::OutOfMemory) => return GraphEnd::OutOfMemory,
            Err(LlvmEnd::Undefined(why)) => return GraphEnd::Undefined(why),
        }
        if matches!(b.term, Term::Ret) {
            return GraphEnd::Ret;
        }
        if *fuel == 0 {
            return GraphEnd::Timeout;
        }
        *fuel -= 1;
        l = match &b.term {
            Term::Ret => unreachable!("returned above"),
            Term::Br(t) => *t,
            Term::CondBr(c, t, e) => {
                let v = match *c {
                    Opd::Reg(r) => read(st, r, m),
                    Opd::Imm(i) => wrap(i as i128, m),
                };
                if v != 0 { *t } else { *e }
            }
            Term::Call(d, k, args, next) => {
                // the call must match the function's definition
                let Some(f) = lfs.get(*k as usize) else {
                    return GraphEnd::Undefined("no such function");
                };
                let sorts = |a: &LArg, p: &LDst| {
                    matches!(
                        (a, p),
                        (LArg::Int(_), LDst::Int(_))
                            | (LArg::Ptr(_), LDst::Ptr(_))
                    )
                };
                let fits = args.len() == f.params.len()
                    && args.iter().zip(&f.params).all(|(a, p)| sorts(a, p));
                if !fits {
                    return GraphEnd::Undefined("not as defined");
                }
                let vs: Vec<V> =
                    args.iter().map(|a| larg_val(a, st, m)).collect();
                let caller = enter(st);
                for (p, v) in f.params.iter().zip(vs) {
                    let p = match *p {
                        LDst::Int(r) => Dst::Int(r),
                        LDst::Ptr(r) => Dst::Ptr(r),
                    };
                    assign(&p, v, st);
                }
                match run_fn(lfs, &f.blocks, st, fuel, m) {
                    GraphEnd::Ret => {}
                    e => return e,
                }
                let v = larg_val(&f.result, st, m);
                leave(st, caller);
                match (d, v) {
                    (None, _) => {}
                    (Some(LDst::Int(r)), V::I(i)) => {
                        st.regs.insert(*r, i);
                    }
                    (Some(LDst::Ptr(r)), V::P(p)) => {
                        st.ptrs.insert(*r, p);
                    }
                    _ => {
                        return GraphEnd::Undefined(
                            "a result of the wrong sort",
                        );
                    }
                }
                *next
            }
        };
    }
}

/// The graph of blocks `bs`, under the functions `lfs`, with `fuel`.
pub fn run_graph(
    lfs: &[LFun],
    bs: &[BasicBlock],
    st: &mut State,
    fuel: u64,
    m: Mode,
) -> GraphEnd {
    let mut left = fuel;
    run_fn(lfs, bs, st, &mut left, m)
}

/// A compiled program's run: its main graph, under its functions' graphs.
pub fn run_lprog(lp: &LProg, st: &mut State, fuel: u64, m: Mode) -> GraphEnd {
    run_graph(&lp.funs, &lp.main.blocks, st, fuel, m)
}
