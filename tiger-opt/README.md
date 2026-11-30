# tiger-opt

The intermediate representation of the Tiger compiler, an optimiser on it,
and code generation from it to a model of LLVM IR, all verified with
[Verus](https://github.com/verus-lang/verus). `tiger-semant` lowers checked
programs to the IR, and `tiger-codegen` writes the model's code as LLVM IR.

```sh
cargo verus verify        # the proofs, from this directory
cargo test -p tiger-opt   # the executable tests
```

Without its default feature `std` the crate is `no_std` with `alloc`, for
the runtime library on SPIM.

## The IR

The IR (`ir.rs`) is Appel's Tree IR with structured control flow. Its
expressions are pure but for faults, and come in two sorts, so that code
generation maps them to LLVM's `iW` and `ptr` with no casts:

- integer expressions (`Exp`): constants, temporaries, `+ - * /`, the
  comparisons `< <= == !=`, loads, and `PtrEq` of two pointers;
- pointer expressions (`PExp`): `nil`, temporaries, string literals and
  loads;
- addresses (`Addr`): field `k` of a record, or element `i` of an array;
  there is no pointer arithmetic;
- statements (`Stm`): moves, stores, sequences, `If`, `While`, and
  `Break(n)`, which leaves `n + 1` loops; calls of Tiger functions
  (`Call`) and of the runtime library (`RtCall`) are statements too.

The runtime's functions (`Rt`) are of three kinds: `Sys`, which deal with
the outside world (`print`, `flush`, `getchar`, `exit`); `Lib`, on values
(`ord`, `chr`, `size`, `substring`, `concat`, `not`, and `string_eq` and
`string_cmp` for the comparisons of strings); and `Alloc`, which make
records and arrays.

A program (`Prog`) is a table of string literals, a table of functions,
each with parameters, a body and a result, and a main statement. Tiger's
`>`, `>=`, `for`, and a `while` whose test needs statements are built from
other nodes, each with a lemma on its meaning (`tiger.rs`). The IR has no
frames: lowering keeps escaping variables in records.

## The semantics

`sem.rs` gives the IR's meaning. **The IR has no undefined behaviour.**

- A `Mode` sets the width, 64 or 32 bits, to which literals are truncated
  too, and what signed overflow does: wrap, or trap.
- Division by zero faults. Expressions are evaluated left to right, and a
  store finds its place before it evaluates the value.
- Memory is blocks of words or of bytes, which only the runtime
  allocates, in order. A field or element of `nil`, and an index outside
  the array, fault.
- A run ends normally, by a `break`, by a fault, by `exit`, or out of
  fuel; each loop iteration and each call uses a unit of fuel. Every end
  keeps the outside world: the events so far and the input left.
- A call runs the body in a state of its own, with the parameters bound,
  and shares memory with the caller. The runtime library is `rt_call`.

`exec` is total, so it gives programs that no type checker would pass a
meaning too. Lowering is not verified; instead, `check_prog` (`wf.rs`)
checks that each call fits its function and no `break` leaves a function
body, and `check_shapes` (`shape.rs`) checks the program against a
certificate of the types it has from the type checker. In a well-typed
program every access fits its block, and runs keep the state well-typed
(`theorem_shapes_sound`).

## The optimiser

Two programs are equivalent (`equiv`, `refine.rs`) when every run of
either is matched by a run of the other that gets at least as far.
`theorem_equiv_sound` proves that, from every state, equivalent programs
end the same way after the same events, diverge together, and get
through the same finite sequences of events.

| Pass                  | Rewrite                       | `size(q)`      |
|-----------------------|-------------------------------|----------------|
| `Simplify`            | constant folding, identities, | `<= size(p)`   |
|                       | reassociation when wrapping   |                |
| `FoldBranches`        | `If` and `While` on constants | `<= size(p)`   |
| `Unroll { max_body }` | `while c do (b; if c then b)` | `<= 2 size(p)` |

Each pass takes `p` to an equivalent `q`. `Unroll` only unrolls innermost
loops of at most `max_body` nodes, and no rewrite removes a fault, since
faults are observable. `run_pipeline` runs passes in order, and proves
each step and each prefix equivalent, within the product of the size
bounds. `optimize_prog` optimises every function and the main statement,
and `theorem_prog_equiv` proves the program equivalent. Every pass keeps
a program well-formed and well-typed.

## Code generation

`lir.rs` models the subset of LLVM IR that code generation emits. Every
register is an `alloca` slot, as in clang's `-O0` output. The heap holds
objects of words or bytes, and an address is an object and a byte offset.
The model has LLVM's undefined behaviour, and is stricter than LLVM in
one way: loading a word of the other sort is undefined too.

| Model instruction | LLVM                                                 |
|-------------------|------------------------------------------------------|
| `Bin`             | `add`/`sub`/`mul` (no `nsw`)                         |
| `BinOvf`          | `llvm.s{add,sub,mul}.with.overflow.iW`               |
| `SDiv`            | `sdiv`                                               |
| `Cmp`             | `icmp` + `zext`                                      |
| `Select`          | `icmp ne 0` + `select`                               |
| `Guard`           | `icmp ne 0` + `br` to a call of the runtime's        |
|                   | `noreturn` error handler                             |
| `PMov`            | copy of a `ptr` slot                                 |
| `PtrEq`           | `icmp eq ptr` + `zext`                               |
| `Load`, `PLoad`   | `getelementptr inbounds i8` + `load iW` / `ptr`      |
| `Store`, `PStore` | `getelementptr inbounds i8` + `store iW` / `ptr`     |
| `Call`            | `call` of a runtime function                         |
| `Br`, `CondBr`    | `br`, and `icmp ne 0` + `br i1`                      |
| `Ret`             | `ret`                                                |

A function is a control-flow graph, and a call of a Tiger function ends a
block. A runtime call follows the runtime's contract, `rt_contract`: it
takes each new object's bytes from the room under the runtime's cap, or
ends the program with `OutOfMemory`. A string is laid out as its bytes, a
record with field `k` in word `k`, and an array with its length in word
`0` and element `i` in word `i + 1` (`layout.rs`).

The theorems relate a run of the code to the IR's, from states that
agree. The code never has undefined behaviour, and ends as the IR does,
in an agreeing state or with the same fault or `exit` in the same world,
or runs out of memory with a prefix of the IR's events. It diverges with
the IR, and its events are always a prefix of the IR's.

- `theorem_block_correct`: straight-line code, one block (`codegen.rs`);
- `theorem_cfg_correct`: statements and functions (`cfg.rs`);
- `theorem_prog_correct`: whole programs, `compile_prog` (`compile.rs`);
- `theorem_compile_correct` and `theorem_compile_diverges`: `compile`,
  the optimiser and then code generation, against the source program.

The executable tests run the optimiser and the generated code on the
interpreters of `tiger-testkit`, on hand-written and random programs in
all four modes. They check the specification, not the proofs.

## Trusted base and limits

- Verus, Z3 and the axioms of `vstd`.
- That `sem.rs` is the intended semantics, and `lir.rs` a faithful model
  of LLVM IR.
- The runtime's contract, `rt_contract`. `tiger-lib` is verified against
  it, but not its ABI layer. Lowering and the emitter are not verified.
- The theorems stop at the main graph's `ret`; the runtime's entry then
  flushes the output and exits.
- The model has no bound on the depth of calls, and a deep recursion can
  overflow the real stack. The theorems allow a run to end for want of
  memory, but do not say that a large enough cap avoids it.
- A value takes a word of `W` bits, so a target whose pointers are
  narrower than its integers needs another model.
