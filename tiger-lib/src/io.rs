//! The functions that deal with the outside world: `print`, `flush`,
//! `getchar` and `exit`.
//!
//! They work through `Io`, a handle on standard output and input whose
//! primitives are trusted: they are `external_body`, their specifications
//! say what they do to the model's outside world (`io_world`: the events
//! so far and the input not read yet), and their bodies, plain Rust, do
//! it.  The buffering policy of `RUNTIME_SPEC.md` §6 is inside them and
//! not in the specifications, since the trace has only the events:
//! reading input flushes the output first, and `sync` flushes it without
//! an event, for the layer below to call before the program ends.
use crate::contract::*;
use std::io::{Read, Write};
#[allow(unused_imports)] // used only in specifications and proofs
use tiger_opt::ir::*;
#[allow(unused_imports)] // used only in specifications and proofs
use tiger_opt::lir::*;
use tiger_opt::sem::*;
use vstd::prelude::*;

/// Where the output goes and the input comes from.
enum Backend {
    /// The process's standard output, buffered, and standard input.
    Std(std::io::BufWriter<std::io::Stdout>, std::io::Stdin),
    /// Output kept in memory, and a given input: for tests.
    Memory {
        out: Vec<u8>,
        input: Vec<u8>,
        pos: usize,
    },
}

verus! {

/// A handle on standard output and input.
#[verifier::external_body]
pub struct Io {
    backend: Backend,
}

/// What `io` has done so far, as the model's outside world: the events it
/// has produced, and the input it has not read yet.
pub uninterp spec fn io_world(io: Io) -> World;

impl Io {
    /// The process's standard output and input.  The input is whatever it
    /// will be: the specification does not know it.
    #[verifier::external_body]
    pub fn std() -> (io: Io)
        ensures
            io_world(io).events == Seq::<Event>::empty(),
    {
        let out = std::io::BufWriter::new(std::io::stdout());
        Io { backend: Backend::Std(out, std::io::stdin()) }
    }

    /// Output kept in memory, and the input `input`: for tests.
    #[verifier::external_body]
    pub fn memory(input: Vec<u8>) -> (io: Io)
        ensures
            io_world(io) == (World { events: Seq::empty(), input: input@ }),
    {
        Io { backend: Backend::Memory { out: Vec::new(), input, pos: 0 } }
    }

    /// Write `bytes` to standard output: the event `Out(bytes)`.
    #[verifier::external_body]
    pub fn write(&mut self, bytes: &[u8])
        ensures
            io_world(*final(self)) == emit(
                io_world(*old(self)),
                Event::Out(bytes@),
            ),
    {
        match &mut self.backend {
            Backend::Std(out, _) => {
                let _ = out.write_all(bytes);
            },
            Backend::Memory { out, .. } => out.extend_from_slice(bytes),
        }
    }

    /// Flush standard output: the event `Flush`.
    #[verifier::external_body]
    pub fn flush(&mut self)
        ensures
            io_world(*final(self)) == emit(io_world(*old(self)), Event::Flush),
    {
        self.sync();
    }

    /// Flush standard output without an event: what the runtime does
    /// before it ends the program, by its buffering policy.
    #[verifier::external_body]
    pub fn sync(&mut self)
        ensures
            io_world(*final(self)) == io_world(*old(self)),
    {
        if let Backend::Std(out, _) = &mut self.backend {
            let _ = out.flush();
        }
    }

    /// Read a byte of standard input: the next one, and the event
    /// `In(Some(c))`; or `None` at the end, and the event `In(None)`.  The
    /// output is flushed first, so that a prompt shows before the program
    /// waits.
    #[verifier::external_body]
    pub fn read(&mut self) -> (r: Option<u8>)
        ensures
            ({
                let (w0, w1) = (io_world(*old(self)), io_world(*final(self)));
                if w0.input.len() > 0 {
                    &&& r == Some(w0.input[0])
                    &&& w1 == World {
                        events: w0.events.push(Event::In(Some(w0.input[0]))),
                        input: w0.input.drop_first(),
                    }
                } else {
                    &&& r == None::<u8>
                    &&& w1 == emit(w0, Event::In(None))
                }
            }),
    {
        match &mut self.backend {
            Backend::Std(out, input) => {
                let _ = out.flush();
                let mut c = [0u8];
                match input.read(&mut c) {
                    Ok(1) => Some(c[0]),
                    _ => None,
                }
            },
            Backend::Memory { input, pos, .. } => {
                let c = input.get(*pos).copied();
                if c.is_some() {
                    *pos += 1;
                }
                c
            },
        }
    }

    /// The output kept in memory (empty for the standard output): for
    /// tests.
    #[verifier::external_body]
    pub fn output(&self) -> Vec<u8> {
        match &self.backend {
            Backend::Std(..) => Vec::new(),
            Backend::Memory { out, .. } => out.clone(),
        }
    }
}

/// `print(s)`: write the characters of `s` to standard output.
pub fn print(io: &mut Io, s: &[u8])
    ensures
        forall|vs: Seq<Val>, h: Heap, room: nat, w: Width|
            str_of(h, ptr_arg(vs, 0)) == s@ ==> #[trigger] rt_contract(
                LRt::Sys(Sys::Print),
                vs,
                h,
                io_world(*old(io)),
                room,
                w,
            ) == RtOut::Ret(None, h, io_world(*final(io)), room),
{
    io.write(s);
    proof {
        reveal(rt_call);
    }
}

/// `flush()`: flush standard output.
pub fn flush(io: &mut Io)
    ensures
        forall|vs: Seq<Val>, h: Heap, room: nat, w: Width|
            #[trigger] rt_contract(
                LRt::Sys(Sys::Flush),
                vs,
                h,
                io_world(*old(io)),
                room,
                w,
            ) == RtOut::Ret(None, h, io_world(*final(io)), room),
{
    io.flush();
    proof {
        reveal(rt_call);
    }
}

/// `getchar()`: the next character of standard input as a string, or the
/// empty string at the end of the input.  The character is read before
/// the string is made, so with no room for it the program ends after the
/// event `In`, as the contract says.
pub fn getchar(io: &mut Io, room: u64, w: Width) -> (r: Result<
    (Vec<u8>, u64),
    Stop,
>)
    ensures
        forall|vs: Seq<Val>, h: Heap|
            str_ends(
                r,
                #[trigger] rt_contract(
                    LRt::Sys(Sys::Getchar),
                    vs,
                    h,
                    io_world(*old(io)),
                    room as nat,
                    w,
                ),
                h,
                io_world(*final(io)),
            ),
{
    let c = io.read();
    let mut s = Vec::new();
    if let Some(c) = c {
        s.push(c);
    }
    proof {
        reveal(rt_call);
        let w0 = io_world(*old(io));
        if w0.input.len() > 0 {
            assert(s@ =~= seq![w0.input[0]]);
        } else {
            assert(s@ =~= Seq::<u8>::empty());
        }
    }
    let need = string_bytes(s.len(), w);
    if need > room as u128 {
        return Err(Stop::OutOfMemory);
    }
    Ok((s, room - need as u64))
}

/// `exit(i)`: end the program with code `i`.
pub fn exit(i: i64) -> (r: Stop)
    ensures
        r == Stop::Exit(i),
        forall|vs: Seq<Val>, h: Heap, wd: World, room: nat, w: Width|
            int_arg(vs, 0) == i as int ==> stops(
                #[trigger] rt_contract(LRt::Sys(Sys::Exit), vs, h, wd, room, w),
                r,
                wd,
            ),
{
    proof {
        reveal(rt_call);
    }
    Stop::Exit(i)
}

} // verus!
