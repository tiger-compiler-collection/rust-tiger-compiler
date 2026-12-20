// SPDX-License-Identifier: LicenseRef-MITNC-1.0

//! Support for the tests of the workspace only. It is not part of the
//! trusted base, because no crate of the compiler depends on it.

pub mod cases;
pub mod ir;
pub mod lir;
pub mod random;
pub mod runtime;
pub mod state;
