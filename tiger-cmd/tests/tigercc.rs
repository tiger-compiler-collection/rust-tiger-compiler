//! `tigercc` as a user runs it. Each program of `testcases/` compiles into
//! an executable, which writes the expected output for its input. A
//! program with errors gives its diagnostics and no output. The options
//! reach the module and the runtime.
//!
//! The runtime's static library is built from the workspace's source in a
//! target directory under `CARGO_TARGET_TMPDIR`, and each test works in a
//! directory of its own there.

use std::fs;
use std::io::Write;
use std::path::{Path, PathBuf};
use std::process::{Command, Output, Stdio};
use std::sync::OnceLock;
use std::thread;

use tiger_lib::abi::{OUT_OF_MEMORY, fault_message};
use tiger_opt::sem::Fault;
use tiger_testkit::{cases, staticlib};

/// The runtime's static library with C's `main`, built once.
fn runtime() -> &'static Path {
    static LIB: OnceLock<PathBuf> = OnceLock::new();
    let tmp = Path::new(env!("CARGO_TARGET_TMPDIR"));
    LIB.get_or_init(|| staticlib::build(&tmp.join("runtime")))
}

/// A new, empty directory for the test `name`.
fn workdir(name: &str) -> PathBuf {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join("tigercc");
    let dir = dir.join(name);
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).unwrap();
    dir
}

/// Run `tigercc` in `dir` with `args`.
fn tigercc(dir: &Path, args: &[&str]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_tigercc"))
        .args(args)
        .current_dir(dir)
        .output()
        .unwrap()
}

/// Run the executable `exe` on `input`.
fn run(exe: &Path, input: &[u8]) -> Output {
    let mut child = Command::new(exe)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    let mut stdin = child.stdin.take().unwrap();
    let input = input.to_vec();
    // the program may end before it reads all of its input
    let writer = thread::spawn(move || {
        let _ = stdin.write_all(&input);
    });
    let out = child.wait_with_output().unwrap();
    writer.join().unwrap();
    out
}

/// Compile `source` in `dir` as `prog.tig` with `args` before it, and
/// give `tigercc`'s output.
fn compile(dir: &Path, source: &str, args: &[&str]) -> Output {
    fs::write(dir.join("prog.tig"), source).unwrap();
    let mut all = args.to_vec();
    all.push("prog.tig");
    tigercc(dir, &all)
}

fn text(bytes: &[u8]) -> &str {
    std::str::from_utf8(bytes).unwrap()
}

/// `out` ends with success and writes nothing on standard error.
fn quiet(out: &Output) {
    let err = text(&out.stderr);
    assert!(out.status.success(), "{:?}: {err}", out.status);
    assert_eq!(err, "");
}

#[test]
fn the_testcases_compile_and_write_their_expected_output() {
    let dir = workdir("testcases");
    let rt = runtime().to_str().unwrap();
    let cases = cases::load();
    assert_eq!(cases.len(), 19);
    let mut failures = vec![];
    for case in &cases {
        let source = case.source.to_str().unwrap();
        let out = tigercc(&dir, &["--runtime", rt, "-o", &case.name, source]);
        // warnings are fine
        let err = text(&out.stderr);
        if !out.status.success() || err.contains(":error:") {
            failures.push(format!("{}: tigercc: {err}", case.name));
            continue;
        }
        let input = case.stdin.as_ref().map(|p| fs::read(p).unwrap());
        let exe = dir.join(&case.name);
        let ran = run(&exe, &input.unwrap_or_default());
        let expected = fs::read(&case.stdout).unwrap();
        if !ran.status.success() || ran.stdout != expected {
            let got = String::from_utf8_lossy(&ran.stdout);
            let err = String::from_utf8_lossy(&ran.stderr);
            let status = ran.status;
            failures.push(format!("{}: {status}\n{got}{err}", case.name));
        }
        fs::remove_file(exe).unwrap();
    }
    assert!(failures.is_empty(), "\n{}", failures.join("\n\n"));
}

#[test]
fn an_error_gives_its_line_and_column_and_no_output() {
    let dir = workdir("errors");
    let error = |source: &str| {
        let out = compile(&dir, source, &[]);
        assert_eq!(out.status.code(), Some(1));
        assert!(out.stdout.is_empty());
        assert!(!dir.join("prog").exists(), "no executable");
        text(&out.stderr).to_owned()
    };
    let syntax = "prog.tig:1.14:error:syntax error: unexpected `in`\n";
    assert_eq!(error("let var x := in x end\n"), syntax);
    let eof = "prog.tig:1.11:error:syntax error: unexpected end of input\n";
    assert_eq!(error("print(\"ab\"\n"), eof);
    let lexical = "prog.tig:2.5:error:syntax error: unexpected character '#'\n";
    assert_eq!(error("print(\n\"a\" # \"b\")\n"), lexical);
    let types = "prog.tig:2.3:error:type mismatch\n";
    assert_eq!(error("let\n  var x : int := \"a\"\nin x end\n"), types);
}

#[test]
fn a_warning_does_not_stop_the_compiler() {
    let dir = workdir("warning");
    let rt = runtime().to_str().unwrap();
    let out = compile(&dir, "(1; print(\"a\"))\n", &["--runtime", rt]);
    assert!(out.status.success());
    let warning = "prog.tig:1.2:warning:dropping non unit type expression\n";
    assert_eq!(text(&out.stderr), warning);
    let ran = run(&dir.join("prog"), b"");
    assert_eq!((ran.status.code(), text(&ran.stdout)), (Some(0), "a"));
}

#[test]
fn the_options_reach_the_module() {
    let dir = workdir("options");
    let source = "print(\"hi\\n\")\n";
    // the program's name, in the current directory
    quiet(&compile(
        &dir,
        source,
        &["--emit", "llvm-ir", "--heap-cap", "4096"],
    ));
    let ir = fs::read_to_string(dir.join("prog.ll")).unwrap();
    let cap = "@tiger_heap_cap = constant i64 4096, align 8";
    assert!(ir.contains(cap), "{ir}");
    assert!(ir.contains("target triple = \"arm64-apple-macosx11.0.0\""));
    assert!(ir.contains("define void @tiger_main()"), "{ir}");
    quiet(&compile(&dir, source, &["--emit", "obj"]));
    let obj = fs::read(dir.join("prog.o")).unwrap();
    // Mach-O for 64 bits
    assert_eq!(obj[..4], 0xfeed_facf_u32.to_le_bytes());
    quiet(&compile(&dir, source, &["--emit", "obj", "-o", "other.o"]));
    assert!(dir.join("other.o").exists());
}

#[test]
fn overflow_wraps_or_stops_the_program() {
    let dir = workdir("overflow");
    let rt = runtime().to_str().unwrap();
    let source = "let var x := 9223372036854775807 in \
                  if x + 1 < 0 then print(\"wrapped\") else print(\"no\") end";
    quiet(&compile(&dir, source, &["--runtime", rt]));
    let ran = run(&dir.join("prog"), b"");
    assert_eq!((ran.status.code(), text(&ran.stdout)), (Some(0), "wrapped"));
    let trap = ["--runtime", rt, "--overflow", "trap"];
    quiet(&compile(&dir, source, &trap));
    let ran = run(&dir.join("prog"), b"");
    assert_eq!(ran.status.code(), Some(1));
    let error = format!("tiger: {}\n", fault_message(Fault::Overflow));
    assert_eq!(text(&ran.stderr), error);
}

#[test]
fn the_heap_cap_reaches_the_runtime() {
    let dir = workdir("heap_cap");
    let rt = runtime().to_str().unwrap();
    // the new string takes a length word and four characters
    let source = "print(concat(\"ab\", \"cd\"))";
    quiet(&compile(
        &dir,
        source,
        &["--runtime", rt, "--heap-cap", "12"],
    ));
    let ran = run(&dir.join("prog"), b"");
    assert_eq!((ran.status.code(), text(&ran.stdout)), (Some(0), "abcd"));
    quiet(&compile(
        &dir,
        source,
        &["--runtime", rt, "--heap-cap", "11"],
    ));
    let ran = run(&dir.join("prog"), b"");
    assert_eq!(ran.status.code(), Some(1));
    assert_eq!(text(&ran.stderr), format!("tiger: {OUT_OF_MEMORY}\n"));
}

#[test]
fn bad_options_and_files_are_reported() {
    let dir = workdir("bad");
    let source = "print(\"hi\")\n";
    let fails = |args: &[&str], message: &str| {
        let out = compile(&dir, source, args);
        assert_eq!(out.status.code(), Some(1), "{args:?}");
        assert_eq!(text(&out.stderr), format!("tigercc: {message}\n"));
    };
    let none = "/nonexistent/libtiger_lib.a";
    let message = format!("no runtime library at {none} (see --runtime)");
    fails(&["--runtime", none], &message);
    let message = "unknown target mips; the targets: aarch64-apple-darwin, \
                   mipsel-unknown-spim";
    fails(&["--target", "mips"], message);
    let message = "a heap cap of -1 bytes is out of range";
    fails(&["--emit", "obj", "--heap-cap", "-1"], message);
    let message = "the output prog.tig would overwrite the program";
    fails(&["-o", "prog.tig"], message);
    let out = tigercc(&dir, &["missing.tig"]);
    assert_eq!(out.status.code(), Some(1));
    let err = text(&out.stderr);
    assert!(
        err.starts_with("tigercc: cannot read missing.tig: "),
        "{err}"
    );
}
