// SPDX-License-Identifier: LicenseRef-MITNC-1.0

//! Semantic analysis of Tiger programs: type checking, escape analysis,
//! and lowering to the IR of `tiger-opt`.

mod check;
pub mod diagnostic;
mod env;
mod escape;
mod translate;
pub mod types;

pub use check::{CheckReport, Lowered, check, lower};
pub use escape::find_escapes;
