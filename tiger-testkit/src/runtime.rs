//! The runtime, written from `RUNTIME_SPEC.md`: what each of its functions
//! does with the characters of strings and with the outside world.  The
//! two interpreters call it, each on its own memory.

use tiger_opt::ir::{Lib, Sys};
use tiger_opt::lir::LRt;
use tiger_opt::sem::Fault;

use crate::state::{Event, State};

/// How a run ends early: a fault, or `exit`.
#[derive(Debug, PartialEq)]
pub enum Stop {
    Fault(Fault),
    Exit(i128),
}

impl From<Fault> for Stop {
    fn from(f: Fault) -> Stop {
        Stop::Fault(f)
    }
}

/// An argument or a result of the runtime: an integer, or the characters
/// of a string.
pub enum RtVal {
    I(i128),
    S(Vec<u8>),
}

/// A function of the runtime (`RUNTIME_SPEC.md` §3, §4) on its arguments
/// and the outside world of `st`: its result, if any.  A string that `nil`
/// points to is empty.  Records and arrays are not here: each side makes
/// them in its own memory.
pub fn runtime(
    f: LRt,
    a: &[RtVal],
    st: &mut State,
) -> Result<Option<RtVal>, Stop> {
    let int = |k: usize| match &a[k] {
        RtVal::I(v) => *v,
        RtVal::S(_) => panic!("a string for an integer"),
    };
    let s = |k: usize| match &a[k] {
        RtVal::S(v) => v.clone(),
        RtVal::I(_) => panic!("an integer for a string"),
    };
    Ok(match f {
        LRt::Sys(Sys::Print) => {
            st.events.push(Event::Out(s(0)));
            None
        }
        LRt::Sys(Sys::Flush) => {
            st.events.push(Event::Flush);
            None
        }
        LRt::Sys(Sys::Getchar) => {
            if st.input.is_empty() {
                st.events.push(Event::In(None));
                Some(RtVal::S(vec![]))
            } else {
                let c = st.input.remove(0);
                st.events.push(Event::In(Some(c)));
                Some(RtVal::S(vec![c]))
            }
        }
        LRt::Sys(Sys::Exit) => return Err(Stop::Exit(int(0))),
        LRt::Lib(Lib::Ord) => {
            Some(RtVal::I(s(0).first().map_or(-1, |&c| c as i128)))
        }
        LRt::Lib(Lib::Chr) => {
            let i = int(0);
            if !(0..=255).contains(&i) {
                return Err(Stop::Fault(Fault::ChrRange));
            }
            Some(RtVal::S(vec![i as u8]))
        }
        LRt::Lib(Lib::Size) => Some(RtVal::I(s(0).len() as i128)),
        LRt::Lib(Lib::Substring) => {
            let (x, i, n) = (s(0), int(1), int(2));
            if i < 0 || n < 0 || i + n > x.len() as i128 {
                return Err(Stop::Fault(Fault::SubstringRange));
            }
            Some(RtVal::S(x[i as usize..(i + n) as usize].to_vec()))
        }
        LRt::Lib(Lib::Concat) => Some(RtVal::S([s(0), s(1)].concat())),
        LRt::Lib(Lib::Not) => Some(RtVal::I((int(0) == 0) as i128)),
        LRt::Lib(Lib::StringEq) => Some(RtVal::I((s(0) == s(1)) as i128)),
        LRt::Lib(Lib::StringCmp) => Some(RtVal::I(match s(0).cmp(&s(1)) {
            std::cmp::Ordering::Less => -1,
            std::cmp::Ordering::Equal => 0,
            std::cmp::Ordering::Greater => 1,
        })),
        LRt::AllocRecord | LRt::InitArray | LRt::InitArrayPtr => {
            unreachable!("not on strings")
        }
    })
}

/// A parameter's or a result's type in a runtime function's declaration.
#[derive(Clone, Copy, Debug, PartialEq)]
pub enum K {
    I,
    P,
}

/// The declaration of a runtime function: `iW` or `ptr` parameters and
/// result.
pub fn decl(f: LRt) -> (Vec<K>, Option<K>) {
    use K::*;
    match f {
        LRt::Sys(Sys::Print) => (vec![P], None),
        LRt::Sys(Sys::Flush) => (vec![], None),
        LRt::Sys(Sys::Getchar) => (vec![], Some(P)),
        LRt::Sys(Sys::Exit) => (vec![I], None),
        LRt::Lib(Lib::Ord) => (vec![P], Some(I)),
        LRt::Lib(Lib::Chr) => (vec![I], Some(P)),
        LRt::Lib(Lib::Size) => (vec![P], Some(I)),
        LRt::Lib(Lib::Substring) => (vec![P, I, I], Some(P)),
        LRt::Lib(Lib::Concat) => (vec![P, P], Some(P)),
        LRt::Lib(Lib::Not) => (vec![I], Some(I)),
        LRt::Lib(Lib::StringEq) => (vec![P, P], Some(I)),
        LRt::Lib(Lib::StringCmp) => (vec![P, P], Some(I)),
        LRt::AllocRecord => (vec![I], Some(P)),
        LRt::InitArray => (vec![I, I], Some(P)),
        LRt::InitArrayPtr => (vec![I, P], Some(P)),
    }
}
