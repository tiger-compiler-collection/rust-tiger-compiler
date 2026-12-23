// SPDX-License-Identifier: LicenseRef-MITNC-1.0

//! Build the runtime of each target from `tiger-lib` and install it in a
//! directory named after the target.

use std::path::{Path, PathBuf};
use std::process::Command;
use std::{env, fs};

pub const TARGETS: [&str; 2] = ["aarch64-apple-darwin", "mipsel-unknown-spim"];

fn root() -> &'static Path {
    let here = Path::new(env!("CARGO_MANIFEST_DIR"));
    here.parent().unwrap_or(here)
}

/// `tiger-runtime-rust`, next to the workspace, where `tigercc` looks.
pub fn default_prefix() -> PathBuf {
    root().parent().unwrap_or(root()).join("tiger-runtime-rust")
}

pub fn default_build() -> PathBuf {
    root().join("target/tiger-install")
}

/// Build the runtime for `target` under `build` and install it as
/// `prefix/<target>/`, replacing what was there.
pub fn install(
    target: &str,
    build: &Path,
    prefix: &Path,
) -> Result<PathBuf, String> {
    let build = build.join(target);
    let files = match target {
        "aarch64-apple-darwin" => {
            vec![(static_lib(&build)?, "libtiger_lib.a")]
        }
        "mipsel-unknown-spim" => vec![
            (spim_assembly(&build)?, "runtime.s"),
            (root().join("tiger-lib/spim/sys.s"), "sys.s"),
        ],
        _ => {
            let all = TARGETS.join(", ");
            return Err(format!("no runtime for {target}; the targets: {all}"));
        }
    };
    let dir = prefix.join(target);
    if dir.exists() {
        fs::remove_dir_all(&dir)
            .map_err(|e| format!("cannot remove {}: {e}", dir.display()))?;
    }
    fs::create_dir_all(&dir)
        .map_err(|e| format!("cannot make {}: {e}", dir.display()))?;
    for (from, name) in files {
        let to = dir.join(name);
        fs::copy(&from, &to).map_err(|e| {
            let (from, to) = (from.display(), to.display());
            format!("cannot copy {from} to {to}: {e}")
        })?;
    }
    Ok(dir)
}

fn cargo(command: &str, build: &Path) -> Command {
    let cargo = env::var_os("CARGO").unwrap_or_else(|| "cargo".into());
    let mut c = Command::new(cargo);
    c.args([command, "--quiet", "--release", "--manifest-path"])
        .arg(root().join("tiger-lib/Cargo.toml"))
        .arg("--target-dir")
        .arg(build)
        // the user's LIBRARY_PATH stops build scripts from linking
        .env_remove("LIBRARY_PATH");
    c
}

fn run(mut c: Command, what: &str) -> Result<(), String> {
    let out = c
        .output()
        .map_err(|e| format!("cannot run cargo for {what}: {e}"))?;
    if out.status.success() {
        Ok(())
    } else {
        let err = String::from_utf8_lossy(&out.stderr);
        Err(format!("cannot build {what}:\n{err}"))
    }
}

fn static_lib(build: &Path) -> Result<PathBuf, String> {
    let mut c = cargo("build", build);
    c.args(["--features", "entry", "--target", "aarch64-apple-darwin"]);
    run(c, "the runtime's static library")?;
    Ok(build.join("aarch64-apple-darwin/release/libtiger_lib.a"))
}

/// The whole runtime as one module of assembly. MIPS has no prebuilt
/// `core` and `alloc`, and `-Z build-std` needs `RUSTC_BOOTSTRAP`; SPIM
/// cannot run MIPS32 R2's instructions.
fn spim_assembly(build: &Path) -> Result<PathBuf, String> {
    let asm = build.join("runtime.s");
    let mut c = cargo("rustc", build);
    c.args(["--target", "mipsel-unknown-none", "--no-default-features"])
        .args(["--features", "entry", "-Z", "build-std=core,alloc"])
        .args(["--crate-type", "staticlib", "--"])
        .arg(format!("--emit=asm={}", asm.display()))
        .env("RUSTC_BOOTSTRAP", "1")
        .env(
            "RUSTFLAGS",
            "-C target-cpu=mips32 -C target-feature=-mips32r2",
        )
        .env("CARGO_PROFILE_RELEASE_LTO", "fat")
        .env("CARGO_PROFILE_RELEASE_CODEGEN_UNITS", "1")
        .env_remove("CARGO_ENCODED_RUSTFLAGS");
    run(c, "the runtime for SPIM")?;
    Ok(asm)
}
