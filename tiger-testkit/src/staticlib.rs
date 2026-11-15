//! The runtime's static library for the tests that link programs.

use std::env;
use std::path::{Path, PathBuf};
use std::process::Command;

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
