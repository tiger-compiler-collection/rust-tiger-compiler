//! The Tiger runtime library: Tiger's standard library (manual A.4) and the
//! functions compiled code calls to make records and arrays and to compare
//! strings, each verified against the runtime's contract
//! (`tiger_opt::lir::rt_contract`, `RUNTIME_SPEC.md`), the same
//! specification code generation trusts.
//!
//! - [`contract`]: how a function's result is stated against the
//!   contract
//! - [`string`]: `ord`, `chr`, `size`, `substring`, `concat`, `not`,
//!   `string_eq` and `string_cmp`, on the characters of strings
//! - [`alloc`]: the bytes `alloc_record`, `init_array` and
//!   `init_array_ptr` take from the room, and their checks
//! - [`io`]: `print`, `flush`, `getchar` and `exit`, on trusted primitives
//!   for standard output and input
//! - [`abi`]: the layer below, trusted: the exports that compiled code
//!   calls, on objects in native memory, and the entry that runs a
//!   compiled program
//!
//! Each function is proved to do what the contract says, for every memory
//! and every list of argument values that its arguments represent: a
//! string argument is the characters of the string the value points to
//! (`nil` being the empty string), and an integer argument the value
//! itself.  It returns the contract's result, or stops the program as the
//! contract says (`Stop`): a fault of its own, `exit`, or no room for the
//! object it makes.
//!
//! What is trusted besides the contract: the primitives of [`io`]
//! (`external_body`, with specifications on the outside world), and
//! [`abi`], which turns the objects in native memory into the slices these
//! functions take, places each new object at the next block as the ABI
//! lays it out, and reports a `Stop` (`RUNTIME_SPEC.md` §2).
#![cfg_attr(not(feature = "std"), no_std)]

// as `rust_alloc`, since this crate has a module `alloc` of its own
extern crate alloc as rust_alloc;

pub mod abi;
pub mod alloc;
pub mod contract;
pub mod io;
pub mod string;
mod sys;
