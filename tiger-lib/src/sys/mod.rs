// SPDX-License-Identifier: LicenseRef-MITNC-1.0

//! What the ABI layer needs from the platform, a backend for each. They are
//! trusted, like the layer above.

#[cfg(feature = "std")]
mod host;
#[cfg(feature = "std")]
pub use host::*;

#[cfg(not(feature = "std"))]
mod spim;
#[cfg(not(feature = "std"))]
pub use spim::*;

#[cfg(all(not(feature = "std"), not(target_arch = "mips")))]
compile_error!("without `std`, the runtime is for MIPS32 on SPIM only");
