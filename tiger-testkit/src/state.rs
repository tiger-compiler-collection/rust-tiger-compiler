// SPDX-License-Identifier: LicenseRef-MITNC-1.0

//! The state of a run, shared by the two interpreters: the temporaries, the
//! memory of the IR, the memory of LLVM in bytes, and the outside world.

use std::collections::HashMap;

use tiger_opt::sem::{Mode, Width};

pub fn bits(m: Mode) -> u32 {
    match m.width {
        Width::W32 => 32,
        Width::W64 => 64,
    }
}

pub fn wrap(v: i128, m: Mode) -> i128 {
    let modulus = 1i128 << bits(m);
    let min = -(modulus / 2);
    (v - min).rem_euclid(modulus) + min
}

pub fn word_size(m: Mode) -> usize {
    bits(m) as usize / 8
}

/// A word of the IR's memory.
#[derive(Clone, Copy, Debug, PartialEq)]
pub enum V {
    I(i64),
    P(u64),
}

/// A block of the IR's memory: the fields of a record, or the elements of
/// an array (the IR does not tell them apart; the layout does).
#[derive(Clone, Debug, PartialEq)]
pub struct Obj {
    pub array: bool,
    pub words: Vec<V>,
}

/// An event of the outside world.
#[derive(Clone, Debug, PartialEq)]
pub enum Event {
    Out(Vec<u8>),
    Flush,
    In(Option<u8>),
}

#[derive(Clone, Debug, PartialEq)]
pub struct State {
    pub regs: HashMap<u32, i64>,
    /// Pointer temporaries (the IR) or `ptr` slots (LLVM), as addresses:
    /// `0` is `nil` or `null`, `literal(k)` is string literal `k`, and
    /// `block_addr(j)` is block `j`.
    pub ptrs: HashMap<u32, u64>,
    /// The IR's memory, by block: records and arrays ...
    pub mem: HashMap<u64, Obj>,
    /// ... and strings.
    pub strs: HashMap<u64, Vec<u8>>,
    /// LLVM's memory: the bytes of each object, by its address.
    pub bytes: HashMap<u64, Vec<u8>>,
    /// The block the runtime allocates next, on either side.
    pub next: u64,
    /// The events so far, and the input not read yet.
    pub events: Vec<Event>,
    pub input: Vec<u8>,
    /// LLVM: the bytes the runtime can still allocate.
    pub room: u64,
}

impl Default for State {
    /// No temporary set, and an empty memory.  Blocks 0 to 15 are for the
    /// tests to put there; the runtime allocates from block 16.
    fn default() -> State {
        State {
            regs: HashMap::new(),
            ptrs: HashMap::new(),
            mem: HashMap::new(),
            strs: HashMap::new(),
            bytes: HashMap::new(),
            next: 16,
            events: Vec::new(),
            input: Vec::new(),
            room: u64::MAX,
        }
    }
}

impl State {
    /// The address of a new block.
    pub fn new_block(&mut self) -> u64 {
        self.next += 1;
        block_addr(self.next - 1)
    }
}

pub fn read(st: &State, r: u32, m: Mode) -> i128 {
    wrap(*st.regs.get(&r).unwrap_or(&0) as i128, m)
}

pub fn read_ptr(st: &State, r: u32) -> u64 {
    *st.ptrs.get(&r).unwrap_or(&0)
}

/// The address of string literal `k`: in LLVM, of its global constant.
///
/// Every address is a multiple of 8, so it is aligned for each word size,
/// and it fits in 32 bits.  Addresses are next to each other: LIR has no
/// pointer arithmetic, so a pointer is always the address of an object,
/// never one inside it.
pub fn literal(k: u32) -> u64 {
    0x1000 + 8 * k as u64
}

/// The address of block `j`, after those of all the literals.
pub fn block_addr(j: u64) -> u64 {
    0x1000_0000 + 8 * j
}

/// The bytes of the words `ws`, little-endian, `W` bits each.
pub fn word_bytes(ws: impl IntoIterator<Item = u64>, m: Mode) -> Vec<u8> {
    let mut bytes = Vec::new();
    for w in ws {
        for j in 0..word_size(m) {
            bytes.push((w >> (8 * j)) as u8);
        }
    }
    bytes
}

/// The bytes of a block as the ABI lays it out, one word per value: a
/// record's fields in order; an array's length, then its elements.
pub fn layout(o: &Obj, m: Mode) -> Vec<u8> {
    let len = o.array.then_some(o.words.len() as u64);
    let words = o.words.iter().map(|v| match *v {
        V::I(x) => x as u64,
        V::P(a) => a,
    });
    word_bytes(len.into_iter().chain(words), m)
}

/// The bytes of a string as the ABI lays it out: its length in a word,
/// then its characters.
pub fn layout_str(s: &[u8], m: Mode) -> Vec<u8> {
    let mut bytes = word_bytes([s.len() as u64], m);
    bytes.extend_from_slice(s);
    bytes
}

/// The state a program with the string literals `strs` starts in, on both
/// sides: no temporary or slot set, the literals, and the input.
pub fn start(strs: &[Vec<u8>], input: &[u8], m: Mode) -> State {
    let mut st = State::default();
    for (k, s) in strs.iter().enumerate() {
        st.strs.insert(literal(k as u32), s.clone());
        st.bytes.insert(literal(k as u32), layout_str(s, m));
    }
    st.input = input.to_vec();
    st
}

/// The temporaries (the IR) or register slots (LLVM) of an activation.
pub type Frame = (HashMap<u32, i64>, HashMap<u32, u64>);

/// A call starts with no temporary set, and the caller's come back when it
/// returns; memory and the outside world are shared.
pub fn enter(st: &mut State) -> Frame {
    (std::mem::take(&mut st.regs), std::mem::take(&mut st.ptrs))
}

pub fn leave(st: &mut State, caller: Frame) {
    (st.regs, st.ptrs) = caller;
}
