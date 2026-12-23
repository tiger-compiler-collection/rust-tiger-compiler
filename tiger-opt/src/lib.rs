// SPDX-License-Identifier: LicenseRef-MITNC-1.0

//! The verified IR of the Tiger compiler, an optimiser on it, and code
//! generation from it to a model of LLVM IR.

#![cfg_attr(not(feature = "std"), no_std)]

extern crate alloc;

pub mod cfg;
pub mod codegen;
pub mod compile;
pub mod fold;
pub mod ir;
pub mod layout;
pub mod lir;
pub mod pipeline;
pub mod prog;
pub mod refine;
pub mod sem;
pub mod shape;
pub mod shape_sound;
pub mod simplify;
pub mod tiger;
pub mod unroll;
pub mod wf;
