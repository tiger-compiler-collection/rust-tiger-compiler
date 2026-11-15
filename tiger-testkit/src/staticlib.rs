//! The runtime for the tests that link programs: the static library for
//! the host, and the assembly for SPIM.

use std::path::{Path, PathBuf};
use std::process::Command;
use std::{env, fs};

/// Build the runtime's static library with C's `main` (the feature
/// `entry`) from the workspace's source, in the target directory `dir`,
/// and give its path. The directory must be one of the test's own, so that
/// the workspace's `libtiger_lib.a` (without `main`) stays as it is.
///
/// The build does not get `LIBRARY_PATH`, which may hold a directory that
/// stops the linker (see `tiger_codegen::link`).
pub fn build(dir: &Path) -> PathBuf {
    let here = Path::new(env!("CARGO_MANIFEST_DIR"));
    let manifest = here.parent().unwrap().join("tiger-lib/Cargo.toml");
    let cargo = env::var_os("CARGO").unwrap_or_else(|| "cargo".into());
    let out = Command::new(cargo)
        .args(["build", "--quiet", "--features", "entry", "--manifest-path"])
        .arg(&manifest)
        .arg("--target-dir")
        .arg(dir)
        .env_remove("LIBRARY_PATH")
        .output()
        .unwrap();
    let err = String::from_utf8_lossy(&out.stderr);
    assert!(out.status.success(), "cannot build the runtime:\n{err}");
    dir.join("debug/libtiger_lib.a")
}

/// Build the runtime for MIPS32 on SPIM, as LLVM's assembly of the whole
/// crate with what it uses of `core` and `alloc` (one module, by fat LTO),
/// from the workspace's source in the target directory `dir`, and give the
/// path of the assembly.  It goes into the file for SPIM with
/// [`spim_sys`] and the program (`tiger_codegen::spim::join`).
///
/// MIPS has no prebuilt standard library in Rust (tier 3), so this builds
/// `core` and `alloc` too (`-Z build-std`), which needs
/// `RUSTC_BOOTSTRAP=1`, here only.  The CPU is the first MIPS32: SPIM does
/// not run MIPS32 R2's instructions.
pub fn build_spim(dir: &Path) -> PathBuf {
    let here = Path::new(env!("CARGO_MANIFEST_DIR"));
    let manifest = here.parent().unwrap().join("tiger-lib/Cargo.toml");
    let cargo = env::var_os("CARGO").unwrap_or_else(|| "cargo".into());
    let out = Command::new(cargo)
        .args(["rustc", "--quiet", "--release", "--manifest-path"])
        .arg(&manifest)
        .args(["--target", "mipsel-unknown-none", "--no-default-features"])
        .args(["--features", "entry", "-Z", "build-std=core,alloc"])
        .args(["--crate-type", "staticlib", "--target-dir"])
        .arg(dir)
        .args(["--", "--emit=asm"])
        .env("RUSTC_BOOTSTRAP", "1")
        .env(
            "RUSTFLAGS",
            "-C target-cpu=mips32 -C target-feature=-mips32r2",
        )
        .env("CARGO_PROFILE_RELEASE_LTO", "fat")
        .env("CARGO_PROFILE_RELEASE_CODEGEN_UNITS", "1")
        .env_remove("CARGO_ENCODED_RUSTFLAGS")
        .env_remove("LIBRARY_PATH")
        .output()
        .unwrap();
    let err = String::from_utf8_lossy(&out.stderr);
    assert!(
        out.status.success(),
        "cannot build the runtime for SPIM:\n{err}"
    );
    let deps = dir.join("mipsel-unknown-none/release/deps");
    let asm = fs::read_dir(&deps)
        .unwrap()
        .filter_map(Result::ok)
        .map(|e| e.path())
        .filter(|p| {
            let name = p.file_name().unwrap().to_string_lossy();
            name.starts_with("tiger_lib-") && name.ends_with(".s")
        })
        .max_by_key(|p| fs::metadata(p).unwrap().modified().unwrap());
    asm.expect("the assembly of the runtime")
}

/// The runtime's system layer on SPIM: `tiger-lib/spim/sys.s`.
pub fn spim_sys() -> PathBuf {
    let here = Path::new(env!("CARGO_MANIFEST_DIR"));
    here.parent().unwrap().join("tiger-lib/spim/sys.s")
}
