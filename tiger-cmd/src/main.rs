// SPDX-License-Identifier: LicenseRef-MITNC-1.0

//! `tigercc`, the Tiger compiler.

use std::ffi::OsString;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::ExitCode;

use clap::{Parser, ValueEnum};
use tiger_codegen::{Artifact, Target, make};
use tiger_opt::compile::compile;
use tiger_opt::sem::{Mode, Overflow};
use tiger_opt::shape::check_shapes;
use tiger_opt::wf::check_prog;
use tiger_semant::diagnostic::line_column;
use tiger_semant::{Lowered, lower};

/// Compile a Tiger program.
#[derive(Parser)]
#[command(name = "tigercc", version)]
struct Args {
    /// The program.
    program: PathBuf,

    /// Where to write the output [default: the program's name, in the
    /// current directory, with `.o`, `.ll`, or `.s` on SPIM].
    #[arg(short, long, value_name = "PATH")]
    output: Option<PathBuf>,

    /// What to write.
    #[arg(long, value_enum, default_value_t = Emit::Exe)]
    emit: Emit,

    /// The target [default: this machine's].
    #[arg(long, value_name = "NAME")]
    target: Option<String>,

    /// What an integer operation that overflows does.
    #[arg(long, value_enum, default_value_t = OnOverflow::Wrap)]
    overflow: OnOverflow,

    /// The cap of the heap in bytes [default: the target's, 512 MiB on a
    /// 64-bit target, 256 KiB on SPIM].
    #[arg(long, value_name = "BYTES", allow_negative_numbers = true)]
    heap_cap: Option<i64>,

    /// The runtime's directory [default: `tiger-runtime-rust/<target>`,
    /// next to the workspace].
    #[arg(long, value_name = "DIR")]
    runtime: Option<PathBuf>,
}

#[derive(Clone, Copy, PartialEq, Eq, ValueEnum)]
enum Emit {
    /// An executable.
    Exe,
    /// An object file.
    Obj,
    /// LLVM IR, as text.
    LlvmIr,
}

#[derive(Clone, Copy, PartialEq, Eq, ValueEnum)]
enum OnOverflow {
    /// Wrap around, at the target's word size.
    Wrap,
    /// Stop the program with an error.
    Trap,
}

enum Stop {
    /// The errors in the program are already printed.
    Program,
    Message(String),
}

fn fail<T>(message: String) -> Result<T, Stop> {
    Err(Stop::Message(message))
}

fn main() -> ExitCode {
    match run(&Args::parse()) {
        Ok(()) => ExitCode::SUCCESS,
        Err(Stop::Program) => ExitCode::FAILURE,
        Err(Stop::Message(m)) => {
            eprintln!("tigercc: {m}");
            ExitCode::FAILURE
        }
    }
}

fn run(args: &Args) -> Result<(), Stop> {
    let target = target(args.target.as_deref())?;
    let path = &args.program;
    let shown = path.display();
    let source = match fs::read(path) {
        Ok(bytes) => match String::from_utf8(bytes) {
            Ok(source) => source,
            Err(_) => return fail(format!("{shown} is not UTF-8")),
        },
        Err(e) => return fail(format!("cannot read {shown}: {e}")),
    };

    let mut program = match tiger_ast::parse(&source) {
        Ok(program) => program,
        Err(e) => {
            let (line, column) = line_column(&source, e.pos);
            let message = e.message;
            eprintln!("{shown}:{line}.{column}:error:syntax error: {message}");
            return Err(Stop::Program);
        }
    };
    let (report, lowered) = lower(&mut program);
    for d in report.diagnostics() {
        eprintln!("{shown}:{}", d.render(&source));
    }
    let Some(Lowered { prog, cert }) = lowered else {
        return Err(Stop::Program);
    };
    // the verified compiler is correct for the programs that pass both
    if !check_prog(&prog) {
        return fail("internal error: the IR is not well-formed".into());
    }
    if !check_shapes(&prog, &cert) {
        return fail("internal error: the IR is not well-typed".into());
    }
    let overflow = match args.overflow {
        OnOverflow::Wrap => Overflow::Wrap,
        OnOverflow::Trap => Overflow::Trap,
    };
    let mode = Mode {
        width: target.width(),
        overflow,
    };
    let Some(lp) = compile(&[], prog, mode) else {
        return fail("internal error: the IR does not compile to LIR".into());
    };

    let out = match &args.output {
        Some(out) => out.clone(),
        None => default_output(path, args.emit, target),
    };
    if same_file(&out, path) {
        let out = out.display();
        return fail(format!("the output {out} would overwrite the program"));
    }
    let runtime;
    let artifact = match args.emit {
        Emit::Exe => {
            runtime = match &args.runtime {
                Some(runtime) => runtime.clone(),
                None => installed_runtime(target),
            };
            for file in target.runtime_files() {
                let f = runtime.join(file);
                if !f.is_file() {
                    let f = f.display();
                    return fail(format!("no runtime at {f} (see --runtime)"));
                }
            }
            Artifact::Executable(&runtime)
        }
        Emit::Obj => Artifact::Object,
        Emit::LlvmIr => Artifact::LlvmIr,
    };
    let cap = args.heap_cap.unwrap_or(target.default_heap_cap());
    let name = path.file_stem().unwrap_or_default().to_string_lossy();
    match make(&lp, target, cap, &name, artifact, &out) {
        Ok(said) => {
            eprint!("{said}");
            Ok(())
        }
        Err(e) => fail(e.to_string()),
    }
}

/// The target named `name`, or this machine's.
fn target(name: Option<&str>) -> Result<Target, Stop> {
    match name {
        Some(name) => Target::from_name(name).ok_or_else(|| {
            let all: Vec<&str> = Target::ALL.iter().map(|t| t.name()).collect();
            let all = all.join(", ");
            Stop::Message(format!("unknown target {name}; the targets: {all}"))
        }),
        None => Target::host().ok_or_else(|| {
            let m = "this machine is not a target; give one with --target";
            Stop::Message(m.into())
        }),
    }
}

fn default_output(program: &Path, emit: Emit, target: Target) -> PathBuf {
    let mut name = OsString::from(program.file_stem().unwrap_or_default());
    match (emit, target) {
        (Emit::Exe, Target::MipselUnknownSpim) => name.push(".s"),
        (Emit::Exe, Target::Aarch64AppleDarwin) => {}
        (Emit::Obj, _) => name.push(".o"),
        (Emit::LlvmIr, _) => name.push(".ll"),
    }
    PathBuf::from(name)
}

/// `a` and `b` name the same file, which exists.
fn same_file(a: &Path, b: &Path) -> bool {
    match (fs::canonicalize(a), fs::canonicalize(b)) {
        (Ok(a), Ok(b)) => a == b,
        _ => false,
    }
}

fn installed_runtime(target: Target) -> PathBuf {
    let here = Path::new(env!("CARGO_MANIFEST_DIR"));
    let root = here.parent().and_then(Path::parent).unwrap_or(here);
    root.join("tiger-runtime-rust").join(target.name())
}
