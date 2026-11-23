//! The targets of the compiler, and how a module becomes an object file
//! and an executable.
//!
//! A target is an architecture and an OS, named like an LLVM triple. What
//! a program means depends only on the target's word size; the rest is
//! for the back end: LLVM's triple, CPU, features and relocation model,
//! and how to link. [`make`] does all of it for a compiled program.
//!
//! The runtime of a target is a directory with the files that
//! [`Target::runtime_files`] names. On the host, an executable links the
//! runtime's static library. SPIM has no linker: a program for it is one
//! file of assembly, which [`crate::spim`] joins from the program's and the
//! runtime's.

use std::path::{Path, PathBuf};
use std::process::{self, Command};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::{env, fs};

use inkwell::OptimizationLevel;
use inkwell::context::Context;
use inkwell::module::Module;
use inkwell::targets::{
    CodeModel, FileType, InitializationConfig, RelocMode, Target as LlvmTarget,
    TargetMachine, TargetTriple,
};
use tiger_opt::compile::LProg;
use tiger_opt::sem::Width;

use crate::spim::{self, Part};
use crate::{Error, add_heap_cap, emit};

/// A target: an architecture and an OS.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Target {
    /// AArch64 macOS.
    Aarch64AppleDarwin,
    /// MIPS32, little-endian, in the SPIM simulator, which has the host's
    /// byte order and no OS but its system calls.
    MipselUnknownSpim,
}

impl Target {
    /// Every target.
    pub const ALL: [Target; 2] =
        [Target::Aarch64AppleDarwin, Target::MipselUnknownSpim];

    /// The name of the target.
    pub fn name(self) -> &'static str {
        match self {
            Target::Aarch64AppleDarwin => "aarch64-apple-darwin",
            Target::MipselUnknownSpim => "mipsel-unknown-spim",
        }
    }

    /// The target named `name`.
    pub fn from_name(name: &str) -> Option<Target> {
        Target::ALL.into_iter().find(|t| t.name() == name)
    }

    /// The target of the machine that the compiler runs on, if there is
    /// one.
    pub fn host() -> Option<Target> {
        if cfg!(all(target_arch = "aarch64", target_os = "macos")) {
            Some(Target::Aarch64AppleDarwin)
        } else {
            None
        }
    }

    /// The size of a word, of an `int` and of a pointer.
    pub fn width(self) -> Width {
        match self {
            Target::Aarch64AppleDarwin => Width::W64,
            Target::MipselUnknownSpim => Width::W32,
        }
    }

    /// The cap of the heap when the user gives none: 512 MiB on a 64-bit
    /// target; 256 KiB on SPIM, whose data segment is 1 MiB unless
    /// `spim -ldata` says otherwise, and the runtime reserves twice the cap.
    pub fn default_heap_cap(self) -> i64 {
        match self {
            Target::Aarch64AppleDarwin => 512 << 20,
            Target::MipselUnknownSpim => 256 << 10,
        }
    }

    /// LLVM's triple. The OS version is macOS 11, the first on AArch64,
    /// so that the linker takes the object for any later version.
    fn triple(self) -> TargetTriple {
        match self {
            Target::Aarch64AppleDarwin => {
                TargetTriple::create("arm64-apple-macosx11.0.0")
            }
            Target::MipselUnknownSpim => {
                TargetTriple::create("mipsel-unknown-none")
            }
        }
    }

    /// LLVM's CPU and features: those of the first Apple M1, as clang's;
    /// the first MIPS32, since SPIM does not run MIPS32 R2's instructions
    /// (it crashes on `ins`), with no FPU and no PIC calls.
    fn cpu(self) -> (&'static str, &'static str) {
        match self {
            Target::Aarch64AppleDarwin => ("apple-m1", ""),
            Target::MipselUnknownSpim => {
                ("mips32", "+soft-float,+noabicalls,-mips32r2")
            }
        }
    }

    /// The relocation model: macOS requires position-independent code;
    /// SPIM's assembly has absolute addresses.
    fn reloc(self) -> RelocMode {
        match self {
            Target::Aarch64AppleDarwin => RelocMode::PIC,
            Target::MipselUnknownSpim => RelocMode::Static,
        }
    }

    /// The files of the runtime, in its directory: the static library,
    /// built with its feature `entry`; or, on SPIM, LLVM's assembly of the
    /// runtime and its system layer (`tiger-lib/spim/sys.s`).
    pub fn runtime_files(self) -> &'static [&'static str] {
        match self {
            Target::Aarch64AppleDarwin => &["libtiger_lib.a"],
            Target::MipselUnknownSpim => &["runtime.s", "sys.s"],
        }
    }

    /// The libraries that a program links after the runtime's static
    /// library: those the runtime needs (rustc's `native-static-libs`).
    fn libs(self) -> &'static [&'static str] {
        match self {
            Target::Aarch64AppleDarwin => &["-lSystem", "-lc", "-lm"],
            Target::MipselUnknownSpim => &[],
        }
    }

    /// LLVM's machine for the target.
    pub fn machine(self) -> Result<TargetMachine, Error> {
        let config = InitializationConfig::default();
        match self {
            Target::Aarch64AppleDarwin => {
                LlvmTarget::initialize_aarch64(&config)
            }
            Target::MipselUnknownSpim => LlvmTarget::initialize_mips(&config),
        }
        let triple = self.triple();
        let target = LlvmTarget::from_triple(&triple)
            .map_err(|e| Error::Target(e.to_string()))?;
        let (cpu, features) = self.cpu();
        target
            .create_target_machine(
                &triple,
                cpu,
                features,
                OptimizationLevel::Default,
                self.reloc(),
                CodeModel::Default,
            )
            .ok_or_else(|| {
                Error::Target(format!(
                    "LLVM has no machine for {}",
                    self.name()
                ))
            })
    }
}

/// Set the triple and the data layout of `module` to those of `tm`.
pub fn configure(module: &Module, tm: &TargetMachine) {
    module.set_triple(&tm.get_triple());
    module.set_data_layout(&tm.get_target_data().get_data_layout());
}

/// Write `module` to `path` as an object file of `tm`.
pub fn write_object(
    tm: &TargetMachine,
    module: &Module,
    path: &Path,
) -> Result<(), Error> {
    tm.write_to_file(module, FileType::Object, path)
        .map_err(|e| Error::Target(e.to_string()))
}

/// The text of `module` as assembly of `tm`.
pub fn write_assembly(
    tm: &TargetMachine,
    module: &Module,
) -> Result<String, Error> {
    let buf = tm
        .write_to_memory_buffer(module, FileType::Assembly)
        .map_err(|e| Error::Target(e.to_string()))?;
    Ok(String::from_utf8_lossy(buf.as_slice()).into_owned())
}

/// Link the object files `objects` and the runtime's static library
/// `runtime` (built with its feature `entry`) into the executable `out`,
/// with the C compiler `cc` as the driver of the system's linker. On
/// success, what the linker wrote, such as warnings: usually nothing.
///
/// The paths are arguments of the child, with no shell, so they may have
/// spaces. The child does not get `LIBRARY_PATH`: the link needs no
/// directory of libraries, and one there can bring in a wrong library (the
/// SDK of the Command Line Tools stops the dev shell's `ld` from finding
/// `libSystem`).
pub fn link(
    target: Target,
    objects: &[&Path],
    runtime: &Path,
    out: &Path,
) -> Result<String, Error> {
    if Target::host() != Some(target) {
        let t = target.name();
        return Err(Error::Link(format!("no linker for {t} on this machine")));
    }
    let output = Command::new("cc")
        .arg("-o")
        .arg(out)
        .args(objects)
        .arg(runtime)
        .args(target.libs())
        .env_remove("LIBRARY_PATH")
        .output()
        .map_err(|e| Error::Link(format!("cannot run cc: {e}")))?;
    let said = String::from_utf8_lossy(&output.stderr).into_owned();
    if output.status.success() {
        Ok(said)
    } else {
        Err(Error::Link(format!(
            "cc ends with {}:\n{said}",
            output.status
        )))
    }
}

/// What [`make`] writes.
#[derive(Clone, Copy, Debug)]
pub enum Artifact<'a> {
    /// The module, as the text of LLVM IR.
    LlvmIr,
    /// An object file.
    Object,
    /// An executable with the runtime in the directory: on SPIM, the one
    /// file of assembly that SPIM runs.
    Executable(&'a Path),
}

/// Make `lp`, a program compiled for `target`'s word size, into `out`: the
/// module named `name`, for `target`, with a heap cap of `cap` bytes, as
/// `artifact`. On success, what the linker wrote, if it ran: usually
/// nothing.
pub fn make(
    lp: &LProg,
    target: Target,
    cap: i64,
    name: &str,
    artifact: Artifact,
    out: &Path,
) -> Result<String, Error> {
    let cx = Context::create();
    let w = target.width();
    let module = emit(&cx, lp, w, name)?;
    let tm = target.machine()?;
    configure(&module, &tm);
    add_heap_cap(&module, cap, w)?;
    match artifact {
        Artifact::LlvmIr => {
            module
                .print_to_file(out)
                .map_err(|e| Error::Target(e.to_string()))?;
            Ok(String::new())
        }
        Artifact::Object => {
            write_object(&tm, &module, out)?;
            Ok(String::new())
        }
        Artifact::Executable(runtime) => match target {
            Target::MipselUnknownSpim => {
                let asm = write_assembly(&tm, &module)?;
                spim_file(&asm, runtime, cap, out)?;
                Ok(String::new())
            }
            Target::Aarch64AppleDarwin => {
                let obj = temp_object(name);
                write_object(&tm, &module, &obj)?;
                let lib = runtime.join(target.runtime_files()[0]);
                let linked = link(target, &[&obj], &lib, out);
                let _ = fs::remove_file(&obj);
                linked
            }
        },
    }
}

/// Write to `out` the file for SPIM of the program's assembly `asm`, with
/// the runtime in the directory `runtime`, for a heap cap of `cap` bytes.
/// It starts with a comment that gives the command that runs it.
fn spim_file(
    asm: &str,
    runtime: &Path,
    cap: i64,
    out: &Path,
) -> Result<(), Error> {
    let read = |file: &str| {
        let path = runtime.join(file);
        fs::read_to_string(&path).map_err(|e| {
            Error::Link(format!("cannot read {}: {e}", path.display()))
        })
    };
    let [lib, sys] = Target::MipselUnknownSpim.runtime_files() else {
        unreachable!("the runtime on SPIM has two files")
    };
    let (lib, sys) = (read(lib)?, read(sys)?);
    let parts = [
        Part { tag: "p", asm },
        Part {
            tag: "r",
            asm: &lib,
        },
    ];
    let joined = spim::join(&parts, &sys)?;
    let file = out.file_name().unwrap_or_default().to_string_lossy();
    // add_heap_cap took the cap: 0 <= cap < 2^31
    let Some(command) = joined.command(cap as u32, &file) else {
        return Err(Error::HeapCap(cap));
    };
    let text = format!(
        "# {file}: a Tiger program and its runtime, for SPIM. Run it with\n\
         #\n#   {command}\n\n{}",
        joined.file
    );
    fs::write(out, text).map_err(|e| {
        Error::Target(format!("cannot write {}: {e}", out.display()))
    })
}

/// A path for an object file that only the link needs, in the system's
/// directory for temporary files: unique to this process and this call.
fn temp_object(name: &str) -> PathBuf {
    static CALLS: AtomicUsize = AtomicUsize::new(0);
    let k = CALLS.fetch_add(1, Ordering::Relaxed);
    let file = format!("tigercc-{}-{k}-{name}.o", process::id());
    env::temp_dir().join(file)
}
