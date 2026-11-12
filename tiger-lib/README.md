# tiger-lib

The Tiger runtime library: Tiger's standard library (manual A.4), and the
functions compiled code calls to make records and arrays and to compare
strings. Each function is verified with Verus against the runtime's
contract, `tiger_opt::lir::rt_contract`, the same specification that code
generation in `tiger-opt` trusts. `RUNTIME_SPEC.md` describes it in words.

```sh
cd tiger-lib && cargo verus verify      # tiger-opt, then tiger-lib
cargo test -p tiger-lib
```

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
- The layer below, not written yet (decision 47 of `OPT_HANDOFF.md`). It
  exports the functions with `extern "C"`, turns the objects in native
  memory into the slices these functions take, places each new object at
  the next block (a string with its length first, an array with its
  length and copies), and reports a `Stop` through the `noreturn` error
  handler or `exit`.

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

Mutation checks:

- Changing the contract in `tiger-opt` makes the proof of the affected
  function fail: a proper prefix last in `compare`, `chr` only up to 127,
  `substring` refusing `i + n = len`, a string without its length word,
  `getchar` returning `"\0"` at the end, or an empty record taking
  nothing.
- Changing a function makes its proof fail, and the tests too, with one
  exception: `size` without the wrap, which no test can reach with a
  string short enough to make.
