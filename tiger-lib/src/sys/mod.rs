//! What the ABI layer needs from the platform, one backend for each: the
//! console (standard output, buffered, and standard input), standard
//! error, the end of the process, memory for the arena, and the slot that
//! holds the running program's runtime.
//!
//! - [`host`], with the feature `std`: Rust's standard library, for the
//!   64-bit hosts;
//! - [`spim`], without it: SPIM's system calls, through `spim/sys.s`, for
//!   MIPS32 on SPIM.
//!
//! Both are trusted, like the layer above.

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
