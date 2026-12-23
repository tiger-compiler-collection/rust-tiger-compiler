// SPDX-License-Identifier: LicenseRef-MITNC-1.0

//! The Tiger runtime library, verified against the runtime's contract,
//! `tiger_opt::lir::rt_contract`, which code generation trusts. The layer
//! that compiled code calls, [`abi`], is not verified.
#![cfg_attr(not(feature = "std"), no_std)]

// as `rust_alloc`, since this crate has a module `alloc` of its own
extern crate alloc as rust_alloc;

pub mod abi;
pub mod alloc;
pub mod contract;
pub mod io;
pub mod string;
mod sys;
