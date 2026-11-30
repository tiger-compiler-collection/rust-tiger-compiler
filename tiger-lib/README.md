# tiger-lib

The Tiger runtime library: Tiger's standard library (manual A.4), and the
functions that compiled code calls to make records and arrays and to
compare strings. Each function is verified with Verus against the
runtime's contract, `tiger_opt::lir::rt_contract`, which code generation
trusts.

```sh
cd tiger-lib && cargo verus verify      # tiger-opt, then tiger-lib
cargo test -p tiger-lib
# the archive to link into compiled programs, with C's main
cargo build -p tiger-lib --release --features entry
```

## The contract

When compiled code calls a runtime function, the contract says what
happens, given the values of the arguments, the heap, the outside world
(the events so far and the input not read yet), and the room left under
the heap's cap. The function returns a value, leaving a new heap, world and
room; or it ends the program with a fault, `exit`, or `OutOfMemory`. A new
object takes from the room:

- a string: its length word and its characters;
- a record: a word per field, but at least one, so that an empty record
  has an address of its own;
- an array: its length word and a word per element.

Each function takes its string arguments as slices of their characters,
with `nil` as the empty string, and its integer arguments as `i64`. It is
proved to return the contract's result, or to stop the program as the
contract says.

Besides the contract and Verus, what is trusted is:

- the primitives of `Io`, whose bodies do what their specifications say
  to the outside world; they also buffer the output, and flush it before
  they read;
- the ABI layer, `abi`, and the platform's backends, `sys`.

## The ABI

- A word, and a Tiger integer, is an `abi::Int`: `i64` on a 64-bit host,
  `i32` on SPIM.
- The runtime exports each function as `tiger_lib_<function>`, with
  `extern "C"`, and the error handler `tiger_lib_fault(i32)`, whose code
  is the position of the fault in `Fault`. A compiled program exports
  `tiger_main` and its heap cap, `tiger_heap_cap`.
- Objects are word-aligned. A string is its length, then its characters;
  a null pointer reads as the empty string. A record is a word for each
  field, and at least one. An array is its length, then its elements.
- New objects come from an arena of twice the cap, which does not move
  while the program runs.
- A fault or no room flushes standard output, writes `tiger: <message>`
  to standard error, and exits with code 1. `exit(i)` flushes and exits
  with code `i as i32`. A program whose main returns exits with code 0.
  An internal error aborts.
- With the feature `entry`, the crate exports the program's entry: C's
  `main`, or `tiger_lib_start` on SPIM. On macOS a program links the
  archive with `-lSystem -lc -lm`.

## Backends

- `sys/host.rs`, with the feature `std` (the default): Rust's standard
  library, on a 64-bit host, with a runtime for each thread.
- `sys/spim.rs`, without it: the crate is then `no_std` with `alloc`.
  SPIM's system calls are in `spim/sys.s`: `write` (15), `read` (14),
  `sbrk` (9) and `exit2` (17), with the C library's `memcpy`, `memmove`
  and `memset`. The arena comes from `sbrk`, and the verified functions'
  temporary vectors from a heap after it, which is at most three times
  the cap, for `concat`.

The runtime for SPIM is LLVM's assembly of the whole crate, with `core`
and `alloc`, in one module; `cargo tiger-install` builds it.
