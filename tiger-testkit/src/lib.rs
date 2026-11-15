//! Support for the tests of the workspace only. It is not part of the
//! trusted base, because no crate of the compiler depends on it.
//!
//! The interpreters of the IR and of LIR run on one `State`, so that a test
//! can start both from the same state and compare where they end.

pub mod cases;
pub mod ir;
pub mod lir;
pub mod random;
pub mod runtime;
pub mod state;
pub mod staticlib;
