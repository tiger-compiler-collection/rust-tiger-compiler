//! How a program ends, in child processes.  This test has no harness: the
//! binary runs again with `TIGER_ABI_CHILD` set to the number of a case,
//! and the child starts a runtime on standard output and input and calls
//! the exports until the program ends.  The parent checks the exit code,
//! standard output and standard error:
//!
//! - a fault, a fault of a runtime function, and no room: the output so
//!   far, then `tiger: <message>` on standard error (after the output, on
//!   one pipe), code 1;
//! - `exit(i)`: the output so far, and code `i` as the OS keeps it;
//! - the room each new object takes, exactly and one byte short; the
//!   arena of twice the cap holds every object that the room allows;
//! - `run`: code 0 when `main` returns, with the output flushed; code 1
//!   before `main` for a negative cap;
//! - internal errors abort.
use std::env;
use std::io::{Read, Write};
use std::process::{self, Command, Stdio};
use std::ptr;
use std::slice;

use tiger_lib::abi::*;
use tiger_lib::io::Io;

const CHILD: &str = "TIGER_ABI_CHILD";

/// A string object laid out as the emitter lays out a literal.
struct Lit(Vec<i64>);

impl Lit {
    fn new(s: &[u8]) -> Lit {
        let mut words = vec![0; 1 + s.len().div_ceil(8)];
        words[0] = s.len() as i64;
        // SAFETY: the words after the first have room for the characters.
        let chars = unsafe {
            slice::from_raw_parts_mut(words[1..].as_mut_ptr().cast(), s.len())
        };
        chars.copy_from_slice(s);
        Lit(words)
    }

    fn ptr(&self) -> *const u8 {
        self.0.as_ptr().cast()
    }
}

/// Start a runtime with a cap of `cap` bytes on standard output and input.
fn begin(cap: i64) {
    start(cap, Io::std()).unwrap();
}

fn print(s: &[u8]) {
    // SAFETY: a literal.
    unsafe { tiger_lib_print(Lit::new(s).ptr()) }
}

/// How a case ends.
#[derive(Debug, PartialEq)]
struct End {
    /// The exit code, or `None` when a signal ends the process.
    code: Option<i32>,
    out: String,
    err: String,
}

struct Case {
    name: String,
    /// What the child does, with `arg`.  It should end the program.
    run: fn(i64),
    arg: i64,
    input: &'static [u8],
    /// Standard error goes to the pipe of standard output.
    merged: bool,
    end: End,
}

fn ends(code: Option<i32>, out: &str, err: &str) -> End {
    End {
        code,
        out: out.to_string(),
        err: err.to_string(),
    }
}

/// An error: code 1, the output `out`, and the message `msg`.
fn error(out: &str, msg: &str) -> End {
    ends(Some(1), out, &format!("tiger: {msg}\n"))
}

/// An internal error: an abort, with the message `msg`.
fn internal(msg: &str) -> End {
    ends(None, "", &format!("tiger: internal error: {msg}\n"))
}

fn case(name: &str, run: fn(i64), arg: i64, end: End) -> Case {
    let name = format!("{name} ({arg})");
    Case {
        name,
        run,
        arg,
        input: b"",
        merged: false,
        end,
    }
}

/// The exit code that the OS keeps of `exit(i)`.
fn kept(i: i64) -> i32 {
    if cfg!(unix) {
        (i & 0xff) as i32
    } else {
        i as i32
    }
}

/// The compiled main of `run`: copy the input to the output.
extern "C" fn echo() {
    loop {
        let c = tiger_lib_getchar();
        // SAFETY: a string that the runtime made.
        unsafe {
            if tiger_lib_size(c) == 0 {
                break;
            }
            tiger_lib_print(c);
        }
    }
}

extern "C" fn ran() {
    print(b"ran");
}

fn cases() -> Vec<Case> {
    let oom = |out: &str| error(out, OUT_OF_MEMORY);
    let mut cs = vec![];
    // ----- faults
    for (k, &f) in FAULTS.iter().enumerate() {
        let run = |k: i64| {
            begin(64);
            print(b"out");
            tiger_lib_fault(k as i32);
        };
        cs.push(case("fault", run, k as i64, error("out", fault_message(f))));
    }
    let mut c = case(
        "fault after output, on one pipe",
        |_| {
            begin(64);
            print(b"out\n");
            tiger_lib_fault(0);
        },
        0,
        ends(Some(1), "out\ntiger: division by zero\n", ""),
    );
    c.merged = true;
    cs.push(c);
    let msg = fault_message;
    use tiger_opt::sem::Fault::*;
    for i in [-1, 256, i64::MIN, i64::MAX] {
        let run = |i: i64| {
            begin(64);
            tiger_lib_chr(i);
        };
        cs.push(case("chr", run, i, error("", msg(ChrRange))));
    }
    for n in [2, -1, i64::MAX] {
        let run = |n: i64| {
            begin(64);
            let s = Lit::new(b"abc");
            // SAFETY: a literal.
            unsafe { tiger_lib_substring(s.ptr(), 2, n) };
        };
        cs.push(case("substring", run, n, error("", msg(SubstringRange))));
    }
    for n in [-1, i64::MIN] {
        let ints = |n: i64| {
            begin(64);
            tiger_lib_init_array(n, 0);
        };
        let pointers = |n: i64| {
            begin(64);
            tiger_lib_init_array_ptr(n, ptr::null_mut());
        };
        let neg = || error("", msg(NegativeSize));
        cs.push(case("init_array negative", ints, n, neg()));
        cs.push(case("init_array_ptr negative", pointers, n, neg()));
    }
    // ----- exit
    for i in [0, 3, 255, 256, -1, i64::MAX] {
        let run = |i: i64| {
            begin(64);
            print(b"bye");
            tiger_lib_exit(i);
        };
        cs.push(case("exit", run, i, ends(Some(kept(i)), "bye", "")));
    }
    // ----- the room: each object takes what the contract says
    // chr: 8 + 1 bytes each, so 18 bytes hold two strings
    let chrs = |cap: i64| {
        begin(cap);
        for c in b'A'..=b'Z' {
            // SAFETY: a string that the runtime made.
            unsafe { tiger_lib_print(tiger_lib_chr(c as i64)) };
        }
    };
    cs.push(case("chr room", chrs, 18, oom("AB")));
    cs.push(case("chr room", chrs, 17, oom("A")));
    // concat: 8 + 5 bytes, then a record of one word
    let concat = |cap: i64| {
        begin(cap);
        let (a, b) = (Lit::new(b"abc"), Lit::new(b"de"));
        // SAFETY: literals, and a string that the runtime made.
        unsafe { tiger_lib_print(tiger_lib_concat(a.ptr(), b.ptr())) };
        tiger_lib_alloc_record(0);
    };
    cs.push(case("concat room", concat, 13, oom("abcde")));
    cs.push(case("concat room", concat, 12, oom("")));
    // substring: 8 + 2 bytes
    let substring = |cap: i64| {
        begin(cap);
        let s = Lit::new(b"abc");
        for _ in 0..2 {
            // SAFETY: a literal, and a string that the runtime made.
            unsafe { tiger_lib_print(tiger_lib_substring(s.ptr(), 1, 2)) };
        }
        print(b"!");
        tiger_lib_alloc_record(0);
    };
    cs.push(case("substring room", substring, 20, oom("bcbc!")));
    cs.push(case("substring room", substring, 19, oom("bc")));
    // getchar: 8 + 1 bytes for a character, 8 for each at the end of the
    // input
    let getchar = |cap: i64| {
        begin(cap);
        for _ in 0..3 {
            // SAFETY: a string that the runtime made.
            unsafe { tiger_lib_print(tiger_lib_getchar()) };
            print(b".");
        }
        tiger_lib_exit(0);
    };
    for (cap, end) in [
        (25, ends(Some(0), "x...", "")),
        (24, oom("x..")),
        (16, oom("x.")),
        (8, oom("")),
    ] {
        let mut c = case("getchar room", getchar, cap, end);
        c.input = b"x";
        cs.push(c);
    }
    // records: max(n, 1) words; arrays: n + 1 words
    let blocks = |cap: i64| {
        begin(cap);
        tiger_lib_alloc_record(3);
        print(b"1");
        tiger_lib_alloc_record(0);
        print(b"2");
        tiger_lib_init_array(2, 5);
        print(b"3");
        tiger_lib_init_array_ptr(0, ptr::null_mut());
        print(b"4");
        tiger_lib_alloc_record(0);
    };
    cs.push(case("block room", blocks, 64, oom("1234")));
    cs.push(case("block room", blocks, 63, oom("123")));
    cs.push(case("block room", blocks, 55, oom("12")));
    cs.push(case("block room", blocks, 31, oom("1")));
    cs.push(case("block room", blocks, 23, oom("")));
    let huge = |n: i64| {
        begin(1 << 20);
        tiger_lib_init_array(n, 0);
    };
    cs.push(case("huge array", huge, i64::MAX, oom("")));
    let record = |n: i64| {
        begin(1 << 20);
        tiger_lib_alloc_record(n);
    };
    cs.push(case("huge record", record, i64::MAX, oom("")));
    // the arena: strings of one character take 9 bytes of room and 16 of
    // the arena, the most padding there is
    let fill = |n: i64| {
        begin(9 * n);
        for _ in 0..n {
            tiger_lib_chr(97);
        }
        print(b"full");
        tiger_lib_chr(97);
    };
    cs.push(case("arena holds the room", fill, 1000, oom("full")));
    // ----- run
    let mut c = case(
        "run echo",
        |cap| unsafe { run(cap, echo) },
        1024,
        ends(Some(0), "hi\nthere", ""),
    );
    c.input = b"hi\nthere";
    cs.push(c);
    cs.push(case(
        "run with a negative cap",
        |cap| unsafe { run(cap, ran) },
        -1,
        error("", "the heap's cap -1 is negative"),
    ));
    cs.push(case(
        "run with no room",
        |cap| unsafe { run(cap, ran) },
        0,
        ends(Some(0), "ran", ""),
    ));
    // ----- internal errors
    cs.push(case(
        "no runtime",
        |_| {
            tiger_lib_chr(65);
        },
        0,
        internal("no runtime is running on this thread"),
    ));
    cs.push(case(
        "no runtime to fault",
        |_| {
            tiger_lib_fault(0);
        },
        0,
        internal("no runtime is running on this thread"),
    ));
    for code in [7, -1, i32::MAX] {
        cs.push(case(
            "unknown fault code",
            |code| {
                begin(64);
                tiger_lib_fault(code as i32);
            },
            code as i64,
            internal(&format!("unknown fault code {code}")),
        ));
    }
    cs
}

fn read_all(r: &mut impl Read) -> String {
    let mut s = String::new();
    r.read_to_string(&mut s).unwrap();
    s
}

/// Run case `i` in a child.
fn spawn(i: usize, c: &Case) -> End {
    let mut cmd = Command::new(env::current_exe().unwrap());
    cmd.env(CHILD, i.to_string()).stdin(Stdio::piped());
    let (mut out, mut err) = (std::io::pipe().unwrap(), None);
    if c.merged {
        cmd.stdout(out.1.try_clone().unwrap()).stderr(out.1);
    } else {
        let e = std::io::pipe().unwrap();
        cmd.stdout(out.1).stderr(e.1);
        err = Some(e.0);
    }
    let mut child = cmd.spawn().unwrap();
    // close the parent's ends of the pipes
    drop(cmd);
    child.stdin.take().unwrap().write_all(c.input).unwrap();
    let out = read_all(&mut out.0);
    let err = err.as_mut().map_or(String::new(), read_all);
    End {
        code: child.wait().unwrap().code(),
        out,
        err,
    }
}

fn main() {
    let cases = cases();
    if let Ok(i) = env::var(CHILD) {
        let c = &cases[i.parse::<usize>().unwrap()];
        (c.run)(c.arg);
        eprintln!("the case did not end the program");
        process::exit(99);
    }
    let mut failed = 0;
    for (i, c) in cases.iter().enumerate() {
        let seen = spawn(i, c);
        if seen == c.end {
            println!("case {} ... ok", c.name);
        } else {
            failed += 1;
            println!("case {} ... FAILED", c.name);
            println!("  expected {:?}\n  seen     {:?}", c.end, seen);
        }
    }
    println!("{} cases, {failed} failed", cases.len());
    if failed > 0 {
        process::exit(1);
    }
}
