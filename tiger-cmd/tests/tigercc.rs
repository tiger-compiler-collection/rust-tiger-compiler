//! `tigercc` as a user runs it. Each program of `testcases/` compiles into
//! an executable, which writes the expected output for its input, on this
//! machine and on SPIM. A program with errors gives its diagnostics and no
//! output. The options reach the module and the runtime.
//!
//! The runtime of each target is built from the workspace's source and
//! installed under `CARGO_TARGET_TMPDIR`, as `cargo tiger-install` does, and
//! each test works in a directory of its own there. The tests that run
//! programs on SPIM say so and run nothing when `spim` is not on the
//! `PATH`.

use std::io::Write;
use std::path::{Path, PathBuf};
use std::process::{Command, Output, Stdio};
use std::sync::OnceLock;
use std::{env, fs, thread};

use tiger_codegen::Target;
use tiger_lib::abi::{OUT_OF_MEMORY, fault_message};
use tiger_opt::sem::Fault;
use tiger_testkit::cases;

/// The runtime for `target`, installed under `CARGO_TARGET_TMPDIR`: its
/// directory.
fn install(target: Target) -> PathBuf {
    let tmp = Path::new(env!("CARGO_TARGET_TMPDIR"));
    let (build, prefix) = (tmp.join("runtime-build"), tmp.join("installed"));
    tiger_install::install(target.name(), &build, &prefix).unwrap()
}

/// The runtime for this machine, installed once.
fn runtime() -> &'static Path {
    static DIR: OnceLock<PathBuf> = OnceLock::new();
    DIR.get_or_init(|| install(Target::host().expect("a target")))
}

/// The runtime for SPIM, installed once.
fn spim_runtime() -> &'static Path {
    static DIR: OnceLock<PathBuf> = OnceLock::new();
    DIR.get_or_init(|| install(Target::MipselUnknownSpim))
}

/// The name of SPIM's target.
const SPIM: &str = "mipsel-unknown-spim";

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
    run_command(Command::new(exe), input)
}

/// Run `command` on `input`.
fn run_command(mut command: Command, input: &[u8]) -> Output {
    let mut child = command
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
    let message = "no runtime at /nonexistent/libtiger_lib.a (see --runtime)";
    fails(&["--runtime", "/nonexistent"], message);
    let message = "no runtime at /nonexistent/runtime.s (see --runtime)";
    fails(&["--target", SPIM, "--runtime", "/nonexistent"], message);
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

#[test]
fn tigercc_looks_for_the_runtime_where_tiger_install_puts_it() {
    let names: Vec<&str> = Target::ALL.iter().map(|t| t.name()).collect();
    assert_eq!(names, tiger_install::TARGETS);
    for (t, dir) in [
        (Target::host().unwrap(), runtime()),
        (Target::MipselUnknownSpim, spim_runtime()),
    ] {
        for file in t.runtime_files() {
            assert!(dir.join(file).is_file(), "{}: {file}", t.name());
        }
    }
    // the installation next to the workspace, if there is one
    let dir = workdir("default-runtime");
    let t = Target::host().unwrap();
    let prefix = tiger_install::default_prefix().join(t.name());
    let lib = prefix.join(t.runtime_files()[0]);
    let out = compile(&dir, "print(\"hi\")\n", &[]);
    if lib.is_file() {
        quiet(&out);
    } else {
        let lib = lib.display();
        let message = format!("tigercc: no runtime at {lib} (see --runtime)\n");
        assert_eq!(text(&out.stderr), message);
    }
}

// ===== SPIM =================================================================

/// Where `spim` is on the `PATH`. If it is not, the test `test` says so.
fn spim(test: &str) -> Option<PathBuf> {
    let path = env::var_os("PATH").unwrap_or_default();
    let found = env::split_paths(&path)
        .map(|d| d.join("spim"))
        .find(|p| p.is_file());
    if found.is_none() {
        println!("{test}: left out, since `spim` is not on the PATH");
    }
    found
}

/// The command at the head of the file for SPIM `file`, in its directory,
/// and its arguments, which the caller may change.
fn spim_command(file: &Path) -> (Command, Vec<String>) {
    let text = fs::read_to_string(file).unwrap();
    let line = text.lines().nth(2).unwrap();
    let command = line.strip_prefix("#   ").unwrap();
    let mut words = command.split(' ').map(String::from);
    assert_eq!(words.next().as_deref(), Some("spim"), "{command}");
    let mut c = Command::new("spim");
    c.current_dir(file.parent().unwrap());
    (c, words.collect())
}

/// Run the file for SPIM `file` on `input` with the command at its head.
fn run_spim(file: &Path, input: &[u8]) -> Output {
    let (mut c, args) = spim_command(file);
    c.args(args);
    run_command(c, input)
}

#[test]
fn the_testcases_run_on_spim() {
    if spim("the_testcases_run_on_spim").is_none() {
        return;
    }
    let dir = workdir("spim-testcases");
    let rt = spim_runtime().to_str().unwrap();
    let mut failures = vec![];
    for case in &cases::load() {
        let source = case.source.to_str().unwrap();
        let file = format!("{}.s", case.name);
        let args = ["--target", SPIM, "--runtime", rt, "-o", &file, source];
        let out = tigercc(&dir, &args);
        let err = text(&out.stderr);
        if !out.status.success() || err.contains(":error:") {
            failures.push(format!("{}: tigercc: {err}", case.name));
            continue;
        }
        let input = case.stdin.as_ref().map(|p| fs::read(p).unwrap());
        let ran = run_spim(&dir.join(&file), &input.unwrap_or_default());
        let expected = fs::read(&case.stdout).unwrap();
        if !ran.status.success() || ran.stdout != expected {
            let got = String::from_utf8_lossy(&ran.stdout);
            let err = String::from_utf8_lossy(&ran.stderr);
            let status = ran.status;
            failures.push(format!("{}: {status}\n{got}{err}", case.name));
        }
    }
    assert!(failures.is_empty(), "\n{}", failures.join("\n\n"));
}

#[test]
fn a_file_for_spim_starts_with_the_command_that_runs_it() {
    let dir = workdir("spim-file");
    let rt = spim_runtime().to_str().unwrap();
    let source = "print(\"hi\\n\")\n";
    quiet(&compile(&dir, source, &["--target", SPIM, "--runtime", rt]));
    let file = fs::read_to_string(dir.join("prog.s")).unwrap();
    let head: Vec<&str> = file.lines().take(4).collect();
    let first =
        "# prog.s: a Tiger program and its runtime, for SPIM. Run it with";
    assert_eq!(head[..2], [first, "#"]);
    let command = "#   spim -quiet -delayed_branches -stext 65536 -ldata ";
    assert!(head[2].starts_with(command), "{}", head[2]);
    assert!(head[2].ends_with(" -file prog.s"), "{}", head[2]);
    assert_eq!(head[3], "");
    // LLVM IR and an object file for SPIM, with 32-bit words
    let ir = ["--target", SPIM, "--emit", "llvm-ir", "--heap-cap", "4096"];
    quiet(&compile(&dir, source, &ir));
    let ir = fs::read_to_string(dir.join("prog.ll")).unwrap();
    assert!(ir.contains("@tiger_heap_cap = constant i32 4096, align 4"));
    assert!(
        ir.contains("target triple = \"mipsel-unknown-none\""),
        "{ir}"
    );
    quiet(&compile(&dir, source, &["--target", SPIM, "--emit", "obj"]));
    let obj = fs::read(dir.join("prog.o")).unwrap();
    // ELF, 32 bits, little-endian, MIPS
    assert_eq!(obj[..6], *b"\x7fELF\x01\x01");
    assert_eq!(obj[18..20], 8u16.to_le_bytes());
    // a cap whose heap and arena do not fit below SPIM's stack
    let big = ["--target", SPIM, "--runtime", rt, "--heap-cap", "400000000"];
    let out = compile(&dir, source, &big);
    assert_eq!(out.status.code(), Some(1));
    let message = "tigercc: a heap cap of 400000000 bytes is out of range\n";
    assert_eq!(text(&out.stderr), message);
}

#[test]
fn programs_on_spim_have_32_bit_words_and_their_heap_cap() {
    let test = "programs_on_spim_have_32_bit_words_and_their_heap_cap";
    if spim(test).is_none() {
        return;
    }
    let dir = workdir("spim-words");
    let rt = spim_runtime().to_str().unwrap();
    let spim = |source: &str, more: &[&str]| {
        let mut args = vec!["--target", SPIM, "--runtime", rt];
        args.extend(more);
        quiet(&compile(&dir, source, &args));
        let ran = run_spim(&dir.join("prog.s"), b"");
        let out = text(&ran.stdout).to_owned();
        (ran.status.code(), out, text(&ran.stderr).to_owned())
    };
    let source = "let var x := 2147483647 in \
                  if x + 1 < 0 then print(\"wrapped\") else print(\"no\") end";
    let wrapped = (Some(0), "wrapped".into(), "".into());
    assert_eq!(spim(source, &[]), wrapped);
    let error = format!("tiger: {}\n", fault_message(Fault::Overflow));
    let trapped = (Some(1), "".into(), error);
    assert_eq!(spim(source, &["--overflow", "trap"]), trapped);
    // the new string takes a length word and four characters
    let source = "(print(concat(\"ab\", \"cd\")); exit(3))";
    let ended = (Some(3), "abcd".into(), "".into());
    assert_eq!(spim(source, &["--heap-cap", "8"]), ended);
    let full = (Some(1), "".into(), format!("tiger: {OUT_OF_MEMORY}\n"));
    assert_eq!(spim(source, &["--heap-cap", "7"]), full);
    // the heap fills up to the cap, within the data that SPIM is given
    let grow = "let var s := \"\" in while 1 do s := concat(s, \"x\") end";
    assert_eq!(spim(grow, &[]), full);
    let double = "let var s := \"ab\" in while 1 do s := concat(s, s) end";
    assert_eq!(spim(double, &["--heap-cap", "1000000"]), full);
    // once no temporary is live, the heap starts again: the loop needs a
    // chunk of it (16 KiB), not the sum of its strings (SPIM's data start
    // with 128 KiB; the arena is twice the cap)
    let cap = 1_000_000;
    let args = ["--target", SPIM, "--runtime", rt, "--heap-cap", "1000000"];
    quiet(&compile(&dir, grow, &args));
    let (mut c, mut args) = spim_command(&dir.join("prog.s"));
    let k = args.iter().position(|w| w == "-ldata").unwrap();
    args[k + 1] = ((128 << 10) + 2 * cap + (64 << 10)).to_string();
    c.args(args);
    let ran = run_command(c, b"");
    let end = (ran.status.code(), text(&ran.stdout), text(&ran.stderr));
    assert_eq!(end, (full.0, "", full.2.as_str()));
}

#[test]
fn spim_runs_a_program_with_any_environment() {
    // SPIM puts the environment on the stack before `main`, which leaves
    // `$sp` 8-byte aligned or not by the number of variables; LLVM's code
    // needs it aligned, and `main` in `sys.s` aligns it
    let Some(spim) = spim("spim_runs_a_program_with_any_environment") else {
        return;
    };
    let dir = workdir("spim-environment");
    let rt = spim_runtime().to_str().unwrap();
    let source = "let var x := 2147483647 in \
                  print(\"a\"); if x + 1 < 0 then () end";
    let args = ["--target", SPIM, "--runtime", rt, "--overflow", "trap"];
    quiet(&compile(&dir, source, &args));
    let error = format!("tiger: {}\n", fault_message(Fault::Overflow));
    for n in 0..4 {
        let (_, args) = spim_command(&dir.join("prog.s"));
        let mut c = Command::new(&spim);
        c.current_dir(&dir).env_clear().args(args);
        c.envs((0..n).map(|k| (format!("V{k}"), "x")));
        let ran = run_command(c, b"");
        let end = (ran.status.code(), text(&ran.stdout), text(&ran.stderr));
        assert_eq!(end, (Some(1), "a", error.as_str()), "{n} variables");
    }
}
