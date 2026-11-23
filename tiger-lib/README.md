# tiger-lib

The Tiger runtime library: Tiger's standard library (manual A.4), and the
functions compiled code calls to make records and arrays and to compare
strings. Each function is verified with Verus against the runtime's
contract, `tiger_opt::lir::rt_contract`, the same specification that code
generation in `tiger-opt` trusts. `RUNTIME_SPEC.md` describes it in words.

```sh
cd tiger-lib && cargo verus verify      # tiger-opt, then tiger-lib
cargo test -p tiger-lib
# the archive to link into compiled programs, with C's main
cargo build -p tiger-lib --release --features entry
```

For MIPS32 on SPIM the runtime is assembly instead; see the backends
below.

## The contract

When compiled code calls a runtime function, the contract says what
happens, given the values of the arguments, the heap, the outside world
(the events so far and the input not read yet), and the room left under
the heap's cap. The function returns a value, leaving a new heap, world and
room; or it ends the program with a fault, `exit`, or `OutOfMemory`. The
contract is `lrt_call`, the specification of each function, together with
the rule that a new object's bytes come from the room:

- a string: its length word and its characters;
- a record: a word per field, but at least one, so that an empty record
  has an address of its own;
- an array: its length word and a word per element.

If there is not enough room, the program ends with `OutOfMemory`.

## What is proved

Each function takes the characters of its string arguments as slices and
its integer arguments as `i64`. It is proved to do what the contract says,
for every memory and every list of argument values that its arguments
represent:

- a string argument holds the characters of the string the value points
  to, with `nil` read as the empty string;
- an integer argument is the value itself.

A function returns the contract's result, or stops the program as the
contract says (`Stop`).

- `string`: `ord`, `chr`, `size`, `substring`, `concat`, `not`,
  `string_eq` and `string_cmp`. A function that makes a string checks
  its arguments first, then computes the bytes the string takes in
  `u128`, where they cannot overflow, compares them with the room, and
  only then makes the string. `substring(s, i, n)` compares `i + n` with
  the length in `i128`, so a huge `n` is a fault, not an overflow.
  `size` wraps the length to `W` bits, as the contract does; only a string
  longer than any cap allows would need it.
- `alloc`: `alloc_record`, `init_array` and `init_array_ptr`. A
  negative length is a fault, whatever the room. The words of the block
  are counted in `u128`, so `init_array(i64::MAX, v)` runs out of memory
  instead of overflowing. Each function returns the room left. The block
  is what the contract says: the words of a record are unspecified until
  the caller writes them; an array has its length, then the copies.
- `io`: `print`, `flush`, `getchar` and `exit`. They work through `Io`,
  a handle on standard output and input, whose primitives are trusted:
  - `write`: the event `Out(bytes)`;
  - `flush`: the event `Flush`;
  - `read`: the next byte and `In(Some(c))`, or `None` and `In(None)` at
    the end of the input;
  - `sync`: flushes without an event, for the end of the program.

  `getchar` reads the character before it makes the string, so with no
  room for it the program ends after the event, as the contract says.

## What is trusted

- The contract itself, and Verus/Z3 and the `vstd` axioms, as for
  `tiger-opt`.
- The primitives of `Io`. They are `external_body`: their specifications
  state what they do to the outside world, and their bodies, plain Rust,
  do it. The buffering policy of `RUNTIME_SPEC.md` §6 is inside them and
  not in the specifications, since the trace has only the events: `read`
  flushes the output first.
- The layer below, `abi` (decision 47 of `OPT_HANDOFF.md`), described in
  the next section.

## The ABI layer

`abi` is plain Rust, outside the proofs, for both word sizes: a word, and
a Tiger integer, is an `abi::Int`, `i64` on a 64-bit host and `i32` on
MIPS32. It exports each
function as `tiger_lib_<function>` with `extern "C"`, and the error
handler `tiger_lib_fault(i32)`, whose code is the position of the fault in
the declaration of `Fault` (`abi::FAULTS`). Each export reads its
arguments from native memory, calls the verified function, and then
places the new object and keeps the room left, or ends the program.

- Objects are word-aligned. A string is its length as an `Int`, then its
  characters; a null pointer reads as the empty string. A record is a word
  for each field, and at least one. An array is its length, then its
  elements.
- New objects come from an arena of twice the cap, reserved once and
  zeroed by the OS when first touched. The room does not count the
  padding after a string's characters, which is shorter than the length
  word, so the arena never fills up before the room runs out. The arena
  does not move while the program runs.
- The state (`Io`, the room, the arena) is in the backend's slot, one
  for each thread on a host: `start(cap, io)` and `finish()`, or
  `run(cap, main)`, which runs a compiled main on standard output and
  input and exits with code 0.
- A fault or no room flushes standard output, writes `tiger: <message>`
  to standard error, and exits with code 1. `exit(i)` flushes and exits
  with code `i as i32`. An internal error, such as a call with no runtime
  running, aborts. The messages are built without `core::fmt`, which
  would make the runtime on SPIM much larger.
- With the feature `entry`, the crate also exports the program's entry
  (C's `main`; on SPIM, `tiger_lib_start`, which `main` in `spim/sys.s`
  calls once it has aligned the stack), which runs `tiger_main` with the
  cap `tiger_heap_cap`, both from the compiled module. It is a feature so
  that Rust programs that link the crate keep their own `main`. The crate
  builds as an rlib and a staticlib; on macOS a program links the archive
  with `-lSystem -lc -lm`.

## Backends

What `abi` needs from the platform is in `sys`, a backend for each, both
trusted: the console (standard output, buffered, and input), standard
error, the end of the process, memory for the arena, and the slot of the
running program's runtime.

- `sys/host.rs`, with the feature `std` (the default): Rust's standard
  library, on a 64-bit host. Each thread has its slot.
- `sys/spim.rs`, without it: the crate is then `no_std` with `alloc`, and
  so is `tiger-opt`, which it uses for `Width` and `Fault`. SPIM's system
  calls are in `spim/sys.s`, as `sysspim.s` is for the C runtime: `write`
  (15), `read` (14, whose 0 marks the end of the input, which
  `read_char` cannot tell from a newline), `sbrk` (9) and `exit2` (17),
  with the C library's `memcpy`, `memmove` and `memset`, and the
  program's `main`: SPIM's start-up code leaves `$sp` aligned to 8 bytes
  or not, by the number of environment variables that it puts on the
  stack, and `main` aligns it, as LLVM's code needs, before it calls
  `tiger_lib_start`. The program has one thread, so the slot is a global.
  The arena comes from `sbrk`; the verified functions' temporary vectors
  come from a heap in one region after it, which starts again whenever no
  block is live, so it is only as large as one call needs at once: at
  most three times the cap, for `concat`.

The runtime for SPIM is LLVM's assembly of the whole crate, with what it
uses of `core` and `alloc`, in one module by fat LTO. MIPS has no prebuilt
standard library in Rust (tier 3), so the build makes `core` and `alloc`
too, which needs `RUSTC_BOOTSTRAP=1`; it is the only place that does. The
CPU is the first MIPS32: SPIM crashes on MIPS32 R2's `ins`. `cargo
tiger-install` builds it (the command is in `tiger-install/src/lib.rs`)
and installs it as `runtime.s`, with `spim/sys.s`, as it does the static
library for the host.

`tiger_codegen::spim::join` joins it, `sys.s` and a compiled program into
the one file that SPIM loads (SPIM has no linker); `tigercc --target
mipsel-unknown-spim` writes that file, headed by the command that runs it:
`spim -quiet -delayed_branches -stext <code> -ldata <data> -file <file>`,
with a text segment for the code and a data segment for the file's data,
the arena (twice the cap) and the heap (three times the cap at most).
SPIM's own segments are 64 KiB of code and 1 MiB of data. When the data
segment cannot grow, SPIM ends the program itself, with its own message
and code 0.

## Tests

`tests/runtime.rs` checks the functions against the manual, read
independently of `tiger-opt`:

- the string functions against Rust's slices, on random strings over
  bytes that tell signed and unsigned order apart: Rust's slice order is
  lexicographic by unsigned bytes, a proper prefix first;
- `substring` with ends near the string's and at `i64::MIN` and
  `i64::MAX`;
- `chr` around its range;
- the room each new string, record and array takes, exactly and one byte
  short;
- negative and huge lengths;
- input and output through an `Io` in memory.

`tests/abi.rs` calls the exports in one process, as compiled code does,
and reads the objects they make as the layout says: new strings, `nil` as
the empty string, the string functions on literals and on new strings,
records and arrays, a run of random allocations that never overlap, and
`start`'s checks. `tests/stop.rs` has no harness: it runs itself again as
a child for each case and checks the exit code, standard output and
standard error of each way a program ends: every fault code, the faults
of `chr`, `substring` and negative arrays, `exit`, the room each object
takes (exactly and one byte short), an arena full of the strings with the
most padding, `run`, and internal errors.

Mutation checks of `abi`: 19 of 20 mutations make a test fail. The one
that does not is `run` without `finish`: when the process exits, the
thread's destructors drop the runtime, which flushes the output anyway.

The runtime on SPIM is checked by the suite `spim` of `tiger-codegen`'s
`tests/runtime.rs`, which runs random programs with 32-bit words on SPIM
and compares them with the interpreter of LIR. Mutations of the backend,
of `sys.s` and of the joining: the end of the input read as a newline,
`exit2` replaced by `exit`, a `memcpy` one byte short, errors on standard
output, `$1` left as it is, and an 8-byte word each make the suite fail
(the last at compile time). A heap that frees any block, not only the
last, does not: no two temporary vectors of the runtime are alive at
once. `tiger-cmd`'s tests run the programs of `testcases/` on SPIM, and
catch a heap that never starts again (a loop of `concat` with only a
chunk of heap) and a `main` that leaves `$sp` as it is (a program run
with 0 to 3 environment variables).

Mutation checks:

- Changing the contract in `tiger-opt` makes the proof of the affected
  function fail: a proper prefix last in `compare`, `chr` only up to 127,
  `substring` refusing `i + n = len`, a string without its length word,
  `getchar` returning `"\0"` at the end, or an empty record taking
  nothing.
- Changing a function makes its proof fail, and the tests too, with one
  exception: `size` without the wrap, which no test can reach with a
  string short enough to make.
