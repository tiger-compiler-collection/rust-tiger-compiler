# tiger-opt

The verified intermediate representation of the Tiger compiler, and an
optional optimiser on it, verified with
[Verus](https://github.com/verus-lang/verus).

```sh
cargo verus verify        # check the proofs (from this directory)
cargo test -p tiger-opt   # run the executable tests
```

Without its default feature `std` the crate is `no_std` with `alloc`: the
runtime for SPIM (`tiger-lib`) uses its types there.

## Where it sits

```text
AST --tiger-semant--> checked AST --lower--> IR
    --(optimise)--> IR --codegen--> LLVM IR
```

The optimiser is optional. It is proved to produce an IR program
*equivalent* to its input, so a correct codegen gives LLVM IR with the same
behaviour whether or not the optimiser runs. Codegen is verified against
a model of the LLVM subset it emits (`src/lir.rs`). So far it covers
integer and pointer code, loads and stores of records and arrays, the
creation of records and arrays, structured control flow, and calls of
the runtime library and of Tiger functions, recursive ones included, and
it compiles whole programs. The compiler from the IR on, the optimiser
and then codegen, has an end-to-end theorem against the source program.
Lowering from the AST does not exist yet.

## The IR

`src/ir.rs` defines the IR. It has structured control flow, and its
expressions are pure apart from faults. Expressions come in two sorts,
integers and pointers, and neither converts to the other, so code
generation can map them to LLVM's `iW` and `ptr` without `ptrtoint` or
`inttoptr`:

- integer expressions (`Exp`): `Const`, `Temp`, `BinOp` with `+ - * /`
  and the comparisons `< <= == !=` (which produce `0`/`1`), `Load` of an
  integer, and `PtrEq`, which compares two pointers;
- pointer expressions (`PExp`): `Nil`, a pointer `Temp`, string literal
  `Str(k)`, and `Load` of a pointer. Records, arrays and strings are
  pointers;
- addresses (`Addr`): `Field(p, k)`, field `k` of the record `p` points
  to, and `Elem(p, i)`, element `i` of the array `p` points to. There is
  no pointer arithmetic;
- statements: `Nop`, `Move` (integer temporary), `PMove` (pointer
  temporary), `Store(addr, value)`, `Seq`, `If`, `While`, and
  `Break(n)`, which leaves the `n + 1` innermost enclosing `While`s (like
  `Sexit n` in CompCert's Cminor). Tiger's `break` is `Break(0)`. The one
  exception is a `break` in a `while` condition. The type checker gives it
  to the enclosing loop, but if the condition needs statements, those run
  inside the `while`'s own IR loop, so lowering makes it `Break(1)`. The
  type checker rejects a `break` outside a loop;
- `Call(d, f, args)`, a call of function `f`, whose result goes to the
  temporary `d` if given. Calls are statements, as after Appel's
  canonicalisation, so expressions stay pure;
- `RtCall(d, f, args)`, a call of the runtime library, whose functions
  come in three kinds, apart in the type `Rt`:
  - `Sys`, the dealings with the operating system: `print`, `flush`,
    `getchar` and `exit`;
  - `Lib`, support functions on values: `ord`, `chr`, `size`,
    `substring`, `concat`, `not`, and `string_eq`/`string_cmp` for the
    comparisons of strings;
  - `Alloc`, creating records (`Record`, from the values of the fields)
    and arrays (`Array` and `ArrayPtr`, for integer and pointer initial
    values). Code generation may expand these into an allocation and
    stores, for LLVM to optimise.

  The string comparisons and the `Alloc` functions are not in Tiger's
  standard library: only lowering calls them. `RUNTIME_SPEC.md` at the
  repository root specifies the library.

Arguments, stored values and results are expressions of either sort
(`Arg`), and destinations and parameters temporaries of either sort
(`Dst`). A program (`Prog`) is a table of string literals, a table of
functions and a main statement. A function (`Fun`) has parameters, a body
and a result expression, which is evaluated after the body.

Tiger's `>`, `>=` and `for`, and a `while` whose condition needs
statements, have no node of their own; see
[From the Tiger AST](#from-the-tiger-ast).

## The specification

`src/sem.rs` defines what a program means. **The IR has no undefined
behaviour.** Arithmetic is set by a `Mode`:

- `width`: `W64`, or `W32` on MIPS32. Values are `W`-bit two's
  complement, and **literals are truncated to `W` bits**, so platform
  differences raise no errors after type checking.
- `overflow`: `Wrap` (the default) wraps signed overflow, including
  `MIN / -1`. `Trap` makes overflow a runtime error instead, like
  `-fsanitize=signed-integer-overflow` with `-fno-sanitize-recover`.

Division by zero is always a runtime error. Expressions are evaluated
left to right. Statements run under a fuel budget that each loop
iteration and each call uses up.

Memory is a map from blocks to objects: words, holding values of either
sort, or the bytes of a string, which never change. A record's fields
and an array's elements are both words: the IR does not tell records and
arrays apart, and how a block is laid out (an array has a length in
front) is code generation's concern. A pointer is `nil` or a block. Only
the runtime library allocates blocks, numbered in order from a counter,
so allocation is deterministic; nothing frees them. Finding a place
evaluates the pointer, then the index, and then checks: a field or
element of `nil` is the fault `Nil`, and an index outside the words the
fault `Bounds`. A field's number needs no check, as the type checker
keeps it inside the record. A store finds its place before it evaluates
the value, as the Tiger manual has assignment evaluate the lvalue first.
A program starts with string literal `k` in block `k` (`prog::init_env`).

The state includes the outside world: the events so far (`Out`, `Flush`
and `In`) and the input not yet read. A run ends in one of these
outcomes, each of which keeps the world, so the events before a fault, an
`exit` or the end of the fuel are observable too:

- `Done(state)`;
- `Fault(kind, world)`: `DivByZero`, `Overflow`, `Nil`, `Bounds`, or one
  of the runtime library's range checks (`ChrRange`, `SubstringRange`,
  `NegativeSize`);
- `Exit(code, world)`, from `exit(code)`, which ends the whole program;
- `Timeout(world)`, out of fuel;
- `Break(n, state)`, when a `break` leaves the statement with `n` more
  loops to leave. `Seq` skips the rest of the sequence, and each
  enclosing `While` ends with `Done(state)` on `Break(0, state)` and
  passes `Break(n + 1, state)` on as `Break(n, state)`.

Runtime calls use no fuel. The library is one spec function, `rt_call`,
of the arguments, the memory and the world, following Appel's manual: it
returns a value or nothing, faults, or exits. `print`, `flush` and
`getchar` add one event each (`lemma_rt_events`), only the `Sys`
functions touch the outside world (`lemma_rt_quiet`), and the library
changes no block it did not allocate (`lemma_rt_frame`). Functions that
return a string return a new block, so the model stays deterministic. A
new record holds exactly the values it is given, so no half-built record
is ever seen.

Statements run against a table of functions. A call evaluates its
arguments left to right and runs the function's body from a state of its
own: the parameters are bound to the arguments, no other temporary is
set, and memory is shared with the caller. The caller then gets the
result in its destination and keeps the callee's memory; its other
temporaries are unchanged. Since every call uses fuel, recursion can
diverge without a loop.

The type checker rejects a call of an undeclared function, a call with
the wrong number or sorts of arguments, a `break` outside a loop of its
own function, and accesses that do not fit the record or array. `exec` is
total, so it still gives such programs a meaning: a missing function
never returns, arguments are bound by position, a value of the wrong sort
reads as `0` or `nil`, a field the record does not have reads as `0` or
`nil` and is not written, an element of a block that holds no array is
out of bounds, and a `break` that leaves a function body ends the body.
`src/wf.rs` shows that a well-formed program (`wf_prog`) never needs the
choices about calls and `break`: its calls name functions of the table
with one argument of the right sort per parameter and assign results to
temporaries of their sort (`lemma_eval_args_sorts`), and
`theorem_wf_no_break` shows that neither its main statement nor any
function body ends in a `break`. Lowering is not verified, so
`check_prog`, proved to compute `wf_prog`, checks what it produces. That
memory is accessed at the right sort and inside its records needs the
types, which the IR does not have; see [Types](#types).

The correctness criterion is `equiv(p, q, mode)` (`src/refine.rs`): under
every table of functions and from every state, every run of either
statement is matched by a run of the other that gets at least as far
(`approx`). A finished run must be matched by one that finishes the same
way; a run that ran out of fuel, by one with at least its events.
`theorem_equiv_sound` proves what this means: **from every state, `p` and
`q` terminate with the same final states, break with the same levels and
states, fault and exit the same way after the same events, diverge
together, and get through the same finite sequences of events.** So a
loop that flushes forever is not equivalent to one that loops silently.
`equiv` is reflexive, symmetric and transitive. Comparing `Break`
outcomes is what makes `equiv` hold for loop bodies, not only for whole
programs. For whole programs, whose functions the optimiser changes too,
see [Programs](#programs).

Two lemmas carry the events through the proofs: a run never takes back
events (`lemma_events_grow`), and more fuel never loses progress
(`lemma_exec_mono`: the run with more fuel gets at least as far). A pass
that does not move or drop runtime calls passes the world along, as it
passes the table of functions: the lock-step passes needed no change, and
the simulations of `Unroll` and of `prog.rs` gained the cases where a run
runs out of fuel.

`set_temp`, `eval_args` and `rt_call` are opaque. Proofs about arbitrary
statements unfold `exec` once for every statement form, and without this
they would also unfold every argument list and every library function,
which costs much of the SMT budget. The few lemmas that need their
definitions `reveal` them.

## From the Tiger AST

`src/tiger.rs` is the interface between the Tiger AST and the IR. It
lists what lowering builds for each construct, and how many loops a
`break` leaves. Most constructs map to an IR node or a runtime call of
their own: `nil`, string literals, field and element accesses, record
creation (`Alloc::Record` on the values of the fields), array creation,
and string comparison (`string_eq`, `string_cmp`). The others are built there
from IR nodes, with `mk_*` functions for lowering, and a lemma states what
each one means:

- `a > b` and `a >= b` are `(a <= b) == 0` and `(a < b) == 0`. `lemma_gt`
  and `lemma_ge` show that they evaluate `a`, then `b`, and then compare.
  Swapping the operands, as in `b < a`, would change which fault comes
  first, for example in `(1 / 0) > (MIN * 2)` under `Trap`.
- `p <> q` on records and arrays is `PtrEq(p, q) == 0` (`lemma_ptr_ne`).
- A `while` whose condition needs statements `pre` before a pure
  expression `c` is `while 1 do (pre; if c then body else Break(0))`.
  `lemma_while_pre` shows that it runs exactly like `tiger_while`, which
  runs Tiger's loop directly. A `break` in `pre` belongs to the enclosing
  loop, so lowering emits it there as `Break(1)`. When the condition needs
  no statements, lowering keeps `While(c, body)`, and `lemma_while_no_pre`
  proves it equivalent.
- `for i := lo to hi do body` is `i := lo; h := hi; if i <= h then
  while 1 do (body; if i == h then Break(0) else i := i + 1)` with a fresh
  `h`. `lemma_for` shows that it runs exactly like `tiger_for`, which
  evaluates the bounds once, left to right, and runs the body for `i` =
  `lo`, ..., `hi`. The loop compares before it increments, so with
  `hi = MAX` it neither overflows under `Trap` nor wraps around forever
  under `Wrap`. The lemma requires that `body` assigns neither `i` nor `h`
  (`writes`). The type checker forbids assigning the loop variable.

`tiger_while` and `tiger_for` use one unit of fuel per iteration, as
`While` does, so both lemmas are equalities.

## Types

The IR has no types: its two sorts are all its semantics needs, and
records and arrays are alike blocks of words in it. Code generation needs
more. It lays out a record, an array and a string differently, and
`sem.rs` gives a meaning to accesses that no typed program makes (a field
past the end of its block, a word of the other sort, an element of a
string), which LLVM code does not reproduce. So lowering hands over,
beside the program, the types it knows from the type checker, as a
certificate (`src/shape.rs`, `Cert`):

- a table of shapes, one per record or array type (the fields' types, or
  the elements' type), numbered as the type checker numbers its types.
  Records are told apart by name, as in Tiger, and a type can refer to
  itself;
- the types of each function's parameters, pointer temporaries and
  result, and of the main statement's pointer temporaries. A type is
  `Int`, `Str`, or `Ref(r)` for record or array type `r`; integer
  temporaries need none.

`check_shapes`, proved to compute `shapes_ok`, checks a program against
its certificate with the type checker's rules: `nil` has the record types
only; `=` and `<>` compare pointers of one record or array type, or
`nil` and a record, and never strings, which are compared by their
characters; fields belong to records and elements to arrays; every
pointer the `Sys` and `Lib` functions take or return is a string; and a
new record or array has the type of the temporary it is assigned to, so
the IR node carries no type. The semantics of the IR does not depend on
the certificate.

`src/shape_sound.rs` proves what the certificate guarantees of a run. A
heap typing gives each block it covers a type: `Str`, or the record or
array type it was made for. A state is well-typed when every such block
holds what its type says (bytes, or words of the types of the fields or
elements), the string literals are strings, and every pointer temporary
holds a value of its type, which is `nil` or a block of that type. Here
`nil` has every pointer type, strings included: a pointer temporary that
was never assigned reads as `nil`. Lowered Tiger never reads one, but the
checker does not show it, so the runtime reads a `nil` string as the
empty string, as the model's `str_of` does; no program can tell the two
apart, since strings are only used by their characters. In a well-typed
state:

- **every access fits**: a well-typed address finds a word that exists
  and has the address's type, in a block of the type of its pointer
  (`lemma_addr_has`). A load reads a word of its sort, a store writes
  one, fields are inside their records and elements inside arrays, so
  none of the meanings `sem.rs` gives to ill-typed accesses is used;
- expressions and arguments evaluate to values of their types, and the
  runtime gets `nil` or bytes for every string (`lemma_str_has`);
- **runs keep the state well-typed**: a well-typed statement that ends
  normally or by a `break` ends in a well-typed state, for a heap typing
  that extends the first (`lemma_exec_has`). Old blocks keep their types,
  and each new block gets one: `Str` for a string, the type of the
  temporary it is assigned to for a record or array. Calls start their
  bodies in a state of the callee's types and return to one of the
  caller's.

A program starts well-typed, so a well-typed program ends well-typed
(`theorem_shapes_sound`). Code generation carries the heap typing along
and lays out each block by its type (see Code generation).

The passes keep a program well-typed, as they keep it well-formed:
`keeps_shapes(s, r)` says that `r` is well-typed wherever `s` is, under
every certificate, and every pass ensures it, next to `keeps_wf`.
Expressions, addresses and arguments have such relations of their own,
since `Simplify` rewrites them. Its rules share the contract `rule_ok`,
which now also requires that the result keeps the types: a folded
constant is well-typed anywhere, an identity returns one of the operands,
and reassociation reuses `x`. The other passes only rebuild statements
from their parts, and `Unroll` copies the loop's own condition and body.

## Passes and what is proved

- `Simplify` (`simplify.rs`): lock-step equivalence;
  `size(q) <= size(p)`.
- `FoldBranches` (`fold.rs`): lock-step equivalence;
  `size(q) <= size(p)`.
- `Unroll { max_body }` (`unroll.rs`): simulation (same or double fuel);
  `size(q) <= 2 size(p)` and
  `size(q) <= size(p) + (max_body + 1) * loops(p)`.

`size` counts IR nodes; `Seq` and `Nop` are glue and count zero. All of
these results hold for both widths and both overflow modes.

**Simplify** rewrites expressions bottom-up. Every rule is a separate
function with the same verified contract, `rule_ok`: when the rule fires,
its result evaluates exactly like its input, faults included, and is no
larger.

- `rule_fold`: an operator on two constants → a constant, when the
  operands and the result fit `W` and nothing faults.
- `rule_identity`: `x+0`, `0+x`, `x-0`, `x*1`, `1*x`, `x/1` → `x`,
  always (a fault in `x` is kept); `x*0`, `0*x`, `x-x` → `0` and
  `x rel x` → a constant, when `x` is `total` (cannot fault).
- `rule_reassoc`: `(x+c1)+c2` → `x+(c1+c2)`, under `Wrap` only.

Faults are observable, so a rule may not remove one. `(a/b) * 0` is
therefore left alone, because `b` may be zero, and so is `a[i] * 0`,
because the access may meet `nil` or an index outside the array.
Comparing pointers cannot fault, so `PtrEq(p, q) * 0` becomes `0`.
Under `Trap`, `x+1` can fault too, so `(x+1) * 0` is kept as well. For
the same reason reassociation needs `Wrap`: under `Trap`,
`(MAX + 1) + -1` faults but `MAX + 0` does not.

**FoldBranches** reduces `If` on a constant to the branch taken. It only
does this when the constant fits `W`, since `2^32` is `0` on a 32-bit
target. It also turns `While` on `0` into `Nop` and drops `Nop` from
sequences.

**Unroll** rewrites an innermost loop whose condition and body together
have at most `max_body` nodes:

```text
while c do b   ==>   while c do (b; if c then b)
```

Only innermost loops are unrolled, so a copy is never copied again. As a
result the code size at most doubles, and each loop adds at most
`max_body + 1` nodes. Both copies of `b` are inside the same `While`, so a
`break` in either copy leaves the same loops as in the original. The
unrolled loop needs less fuel, so the proof is a simulation in both
directions: the unrolled program gets as far as the original with the same
fuel, and the original as far as the unrolled one with twice the fuel.

## Pipelines

`run_pipeline(passes, p, mode)` (`src/pipeline.rs`) runs the passes in
order and returns every intermediate program, `trace[0] = p` through
`trace[n]`. It proves:

- **every step is correct**: `equiv(trace[i], trace[i+1])` and
  `size(trace[i+1]) <= growth(passes[i]) * size(trace[i])`, where `growth`
  is 2 for `Unroll` and 1 otherwise;
- **every prefix is correct**: `equiv(p, trace[i])` and
  `size(trace[i]) <= growth_bound(passes[..i]) * size(p)`, where
  `growth_bound` is the product of the factors.

`optimize` returns only the final program, with the same guarantees.

## Programs

`optimize_prog(passes, p, mode)` (`src/prog.rs`) runs the passes on the
main statement and on every function body, and simplifies every
function's result. It keeps the string literals, so the optimised program
starts in the same state. Each piece is `equiv` to the original under every
table, as above, but a call now runs the optimised body. That is covered
by `theorem_prog_equiv`: **replacing every function by one with the same
parameters and an equivalent body and result, and the main statement by
an equivalent one, gives an equivalent program** (`prog_equiv`, with the
same soundness theorem as `equiv`). Its proof runs a statement under the
new functions in place of the old by induction on fuel. At a call it
switches to the new body, which may need different fuel (an unrolled loop
needs less), so it states the fuel it needs rather than keeping it.
`optimize_prog` also keeps every body within the size bound of the
pipeline, and keeps a well-formed program well-formed: every pass keeps
the loops a `break` needs and the calls a statement makes (`keeps_wf`),
so code generation can rely on well-formedness. In the same way it keeps
a program well-typed under every certificate (`keeps_shapes`,
`lemma_keeps_shapes_prog`): the certificate lowering gives for a program
holds for its optimised form too.

## Code generation

`src/lir.rs` models the subset of LLVM IR that codegen emits, following
the LLVM Language Reference. Its machine state (`LState`) is a type of
its own: integer and pointer slots, the heap, the outside world, and the
room the runtime's allocator has left (`room`, in bytes).
Every register stands for an `alloca` slot of type `iW` or `ptr`, as in
clang's `-O0` output, and `mem2reg` later turns the slots into SSA
values. An instruction reads its operands from slots and writes its
result to a slot. The heap holds the objects the runtime allocated and
the string literals. A pointer is `null` or an object (its provenance),
and an address is an object and a byte offset. Every Tiger value takes
one word of `W` bits, as pointers are `W` bits wide on every target
planned, so an object of words has a word at each byte offset `k * W/8`.

The model includes LLVM's undefined behaviour: `sdiv` by zero or of
`MIN` by `-1`, and an access with no word at its address (`null`, out of
bounds, misaligned). Where LLVM is lenient the model is strict: loading
an integer from a word that holds a pointer, or a pointer from one that
holds an integer, is undefined too, so the proofs show that codegen never
does it. Arithmetic carries no `nsw`, so it wraps.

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
| `Call`            | `call` of a runtime function, its result stored to a |
|                   | slot                                                 |
| `Br`, `CondBr`    | `br`, and `icmp ne 0` + `br i1` (block terminators)  |
| `Ret`             | `ret` (block terminator)                             |

A `Call` of a runtime function follows the runtime's contract,
`rt_contract`, which is trusted: the library's specification, with the
room rule below. Strings are laid out the same way in the heap and in the
IR's memory, as bytes, so for the `Sys` and `Lib` functions the
specification is the IR's `rt_call` on the heap (`lrt_call`). The
allocation functions make blocks as the layout has them:
`alloc_record(n)` a block of `n` words
whose contents are unspecified (an uninterpreted `junk`, so the proofs
hold whatever the runtime leaves there, and it need not clear them), and
`init_array(n, v)` and `init_array_ptr(n, p)` the length and then `n`
copies, or `NegativeSize` for `n < 0`. A call that allocates takes the
object's bytes from `room`: a length word and the characters for a
string, a word per value for an object of words, but at least one word,
so that an empty record has an address of its own. If there are not
enough, the program ends with `OutOfMemory`, as the runtime's allocator
ends it when its cap is reached. The operands must have the
sorts of the function's parameters, and the slot for the result the sort
of its result; otherwise the call would not match the declaration, and
the model makes it undefined. A fault, an `exit` and `OutOfMemory` keep
the outside world, so the events before them are observable.

A function (`LFun`) is a control-flow graph: basic blocks of
instructions, each ended by a terminator (`br`, a conditional `br`, a
call of a Tiger function, or `ret`), with its parameters, its result and
its scratch base. `run_cfg` runs a graph, given the program's functions.
A call runs the callee in a new activation, whose slots all read `0` or
`null` but for the parameters (codegen clears them on entry); when the
callee returns, the caller has its own slots back, with the callee's heap,
world and room, and the result in the slot given. Saving registers across
a call is the backend's business, below this model. LLVM has no fuel; the
model uses a unit of fuel per jump and per call, the callee's included,
and a run that returns has the fuel it did not use left for the caller.
So a run that never ends, by a loop or by recursion, runs out of every
fuel. A run that runs out of fuel keeps the outside world as well, and
the events only grow, along a run and with more fuel
(`lemma_run_cfg_events`, `lemma_run_cfg_events_mono`).

`src/layout.rs` says how a machine state represents a state of the IR.
The heap has the IR's blocks under the same numbers, each laid out by its
type in a heap typing (see Types): a string as its bytes, a record with
field `k` in word `k`, and an array with its length in word `0` and
element `i` in word `i + 1` (`lay_out`, `mem_rel`). Every block of words
fits in the address space, so the byte offset of each of its words is an
`iW`. A machine state *agrees* with a state of the IR (`agree`) when the
IR's state is well-typed, every register below the scratch base holds
what the temporary of that number holds, integer and pointer alike, the
heap lays out the IR's memory, and the outside world is the same. A
program starts in agreeing states (`lemma_init_agree`).

`src/codegen.rs` translates expressions, and straight-line statements
(`Nop`, `Move`, `PMove`, `Store`, `Seq`, and `RtCall` of the `Sys` and
`Lib` functions), to one basic block. A pointer
expression that does not read memory is an operand without code: `nil`
is `null`, pointer temporary `x` is pointer register `x`, and string
literal `k` is its global constant. A comparison of pointers is
`icmp eq ptr`, and `PMove` a copy into a pointer register; the pointer
has the temporary's type, so the IR's state stays well-typed
(`lemma_agree_set_ptr`).

A field or an element is found by code that computes the pointer and,
for an element, the index, then checks them in the IR's order: `nil`
first (`icmp eq ptr` and a guard), then the bounds, against the length
in word `0` of the array, with two signed comparisons and two guards
(LLVM may merge them into one unsigned one). It leaves the pointer and
the byte offset of the word: `k * S` for field `k`, an immediate, and
`(i + 1) * S` for element `i`, computed after the checks, where it
cannot wrap, since every block fits in the address space
(`addr_code_ok`, with `lemma_field_code` and `lemma_elem_code`). A load
or a store uses that word, which holds what the IR's place holds
(`lemma_lay_read`); a store writes a value of the place's type, so the
IR's state stays well-typed and laid out (`lemma_agree_write`). Under
`Trap`, `+ - *` use the overflow intrinsics and a guard. Division guards
against zero,
then replaces a divisor of `-1` by `1` with `select` before the `sdiv`,
and selects `0 - x` for `x / -1`. That negation wraps or traps like any
other overflow, so `sdiv` never meets its undefined cases.

A runtime call is the code for its arguments, left to right, each into
an operand of its sort (`args_code_ok`), then a `call` with those
operands, whose result goes straight to the register of the IR's
temporary. A string the runtime reads has the same characters in the
heap, as it is laid out as itself (`lemma_str_same`), so the runtime does
on the heap what it does on the IR's memory: the same result, fault or
`exit`, the same events, and the same new string, at the same block
number, since both sides allocate next at the same block
(`lemma_lib_same`). The states then agree for the heap typing extended
with the new string, of type `Str` (`lemma_rel_alloc`,
`lemma_agree_after`, and `lemma_lib_has` for the IR's state). An array is
the same, with `init_array` or `init_array_ptr`: the runtime makes the
array as the layout has it, its length first (`lemma_array_call_at`).

A record is expanded, so that LLVM sees and can optimise its stores:
the code for the fields, then `alloc_record(n)` into a scratch pointer
register `p`, a store of each field at the constant byte offset `k * S`,
and `x := p`. The stores need no checks: the block is new, and every
offset is inside it. The result goes to `x` only at the end, since a
field may be `x` itself (`x := {tl = x}` stores the old `x`). Between the
call and the last store the heap has a block that the IR's memory has
not yet, so the states do not agree there; the proof follows the block
word by word (`lemma_init_stores`) until it holds the fields, as the IR's
new record does, and the states agree again (`lemma_record_code`). The
proof holds whatever `alloc_record` leaves in the block, since every word
is written before anything reads it.

The proofs are Hoare-style. The correctness of a piece of code is a
triple (`computes` for operators, `exp_code_ok` for expressions,
`stm_code_ok` for statements). The triples for IR code hold under every
certificate under which the code is well-typed, and every heap typing:
from a machine state that agrees with the IR's, expression code computes
the IR's value, and statement code ends in a state that agrees with the
IR's end state, for a heap typing that extends the first (`agree_grown`;
a call that makes a string, a record or an array makes it grow), or
faults or exits as the IR
does, in the same world, or runs out of memory with a prefix of the IR's
events (`ends_as`). Three rules cover single
instructions: `rule_write` (`{ } i { d = v }`, with every other register,
the heap and the world unchanged), `rule_write2` (two results) and
`rule_guard`. Each operator's proof is a proof outline: one rule
application per instruction, followed by a comment giving the assertion
that holds after it.

Let the statement be well-typed under a certificate, and let the block
start in a machine state that agrees with the IR's under a heap typing.
`theorem_block_correct` proves that the block then:

- **never has undefined behaviour**;
- ends in a state that agrees with the IR's end state, for a heap typing
  that extends the first, or faults or exits as the IR does, in the same
  world;
- or the runtime has no room for an object, and the block ends with a
  prefix of the IR's events.

`src/cfg.rs` translates structured statements (`If`, `While`, `Break`
and calls of Tiger functions around straight-line code) to a
control-flow graph. The code for a statement takes consecutive blocks:
straight-line code is one block that jumps on; `If` and `While` start
with a block that computes the condition and branches; the body of a
`While` jumps back to that block; `Break(n)` jumps to the exit of the
`n + 1`-th enclosing loop; and a call is a block that computes the
arguments and ends with the call, which goes on at the next code. A
function is a graph of its own (`compile_fun`, `fun_cfg_ok`): its body
from block `0`, then a block that computes the result and returns, with
each parameter bound to the register of its temporary. Its scratch base
is above every temporary of the function: the body's, the result's and
the parameters'. As in
CompCert, the proof has two steps. `stm_cfg_ok` states what the blocks
hold for a statement, and `compile_cfg` is proved to build blocks of
which it holds. `lemma_cfg` proves that such blocks run as the statement
does: from the block where its code starts, they reach the block where
the next code starts (or the exit of a loop) in a state that agrees with
the IR's, or fault or exit in the same way, or run out of fuel when the
IR does, with a prefix of its events, and get past those events with more
fuel (`times_out`, `passes`). Or they run out of memory, at a point the
IR's run gets to, so with a prefix of its events (`ooms_after`);
`lemma_cfg` says which.

A call is proved by `lemma_cfg_call`, which applies `lemma_cfg` to the
callee's body with a unit of fuel less, as `exec` runs it; the two
lemmas recurse on the fuel first. It needs the program's functions to be
well-typed (`funs_have`) and their graphs to be code for them
(`funs_cfg_ok`). The callee starts in states that agree whatever its
scratch base, since no other temporary or register is set
(`lemma_entry_agree`); the caller gets its registers back, with the
callee's heap and the result in the register of the destination
(`lemma_return_agree`). A fault, an `exit`, a timeout or want of room in
the callee ends the caller the same way, a unit of fuel later.

The IR and the graph need different fuel. A `While` or a call uses fuel
and passes the rest to the body, so fuel bounds the iterations of each
loop and the depth of calls; the graph uses fuel per jump and per call,
callees' included, so fuel bounds them in total. `theorem_cfg_correct`
relates them in both directions. Started, as above, in a machine state
that agrees with the IR's, under graphs of the program's functions, the
graph:

- **never has undefined behaviour**;
- when it ends with some fuel, the IR ends the same way with that fuel:
  returns in an agreeing state, or faults or exits as the IR does, in
  the same world;
- when the IR ends, ends the same way with enough fuel, and when the IR
  runs out of fuel, runs out of the same fuel;
- or, instead of any of these, runs out of memory, with a prefix of the
  IR's events;
- with the same fuel, has a prefix of the IR's events however it stops,
  and when the IR runs out of fuel, gets past the IR's events with
  enough fuel, unless it runs out of memory (`gets_past`);

so the two also diverge together, and a run that never ends prints what
the IR prints: nothing more, and nothing less unless memory runs out.
On every target and under every cap, what the graph prints is a prefix
of what the IR prints.

`src/compile.rs` compiles whole programs. `compile_prog` keeps the
string literals and compiles every function and the main statement to a
graph each. Tiger has no `main`: the main statement is the top-level
expression, so its graph is a plain one that nothing calls. The compiled
program runs the main graph from the start state, under the functions'
graphs (`run_prog`), and its `ret` is the normal end. The runtime's entry
calls it, then flushes the output and exits with code `0`
(`RUNTIME_SPEC.md` §4), outside these theorems. `theorem_prog_correct`
is `theorem_cfg_correct` from the start state, for a program that is
well-typed under its certificate; it adds that the main statement never
ends by a `break`, as code for a `break` needs a loop to leave
(`lemma_cfg_breaks`).

`compile(passes, p, mode)` is the compiler from the IR on: the optimiser
with any list of passes (none to keep the program as it is), then
`compile_prog`. Only proved passes can be in it, so the optimised program
is equivalent to the source. `theorem_compile_correct` relates a run of
the compiled program to the source's. The optimiser changes the fuel a
run needs, so they are related up to fuel, as `prog_equiv` relates
programs:

- what the compiled program does with some fuel, the source does with
  some fuel (`machine_in_source`): it returns in an agreeing state, or
  faults or exits as the source does, in the same world, and when it runs
  out of fuel or memory, its events are a prefix of the source's;
- what the source does with some fuel, the compiled program does with
  some fuel, unless it runs out of memory (`source_in_machine`), and
  when the source runs out of fuel, the compiled program gets past its
  events with enough fuel;
- and when the source runs out of every fuel, the compiled program runs
  out of every fuel or of memory (`theorem_compile_diverges`).

## Executable tests

`tests/engine.rs` contains an independent interpreter that mirrors
`src/sem.rs`. It runs the compiled optimiser on hand-written examples and
on random programs under all four modes, and checks equivalence in both
directions and the size bound. These tests check the specification itself,
not the proofs: they would catch a spec that says something different from
what was meant. For example, the random test fails if the `total` check
on `x * 0` or the `Wrap` check on reassociation is removed, or if loads
count as `total`. Other tests
run the Tiger constructs: `>` with faulting operands, a `break` in a
`while` condition, and `for` up to `MAX`. The naive
`while i <= hi do (body; i := i + 1)` fails that last test: it overflows
under `Trap` and never ends under `Wrap`. The interpreter also keeps the
events, and the random tests check `approx` in both directions, so a run
that runs out of fuel must keep its events too: if `FoldBranches` dropped
`flush()`, both random tests would fail. The interpreter runs calls too,
and a random test optimises programs of three functions and a main
statement with `optimize_prog`. It fails if `optimize_prog` drops the
parameters or changes a result. It also checks that well-formed programs
stay well-formed. A separate test checks `check_prog` against the type
checker's rules, sorts included.

The interpreter has the memory model and the runtime library too, and the
random programs read and write records and arrays (sometimes through
`nil` or outside the bounds), move pointers, and call every library
function with input to read. Hand-written tests check the faults and
their order (the index before the `nil` check, the place before the
stored value), sharing through pointers, fresh blocks for every string
result, the string functions against the manual (`substring`'s range,
`chr`'s range, lexicographic order by unsigned bytes with a proper
prefix first), and `getchar` at the end of the input. If `FoldBranches`
dropped `print`, both random tests would fail.

`tests/codegen.rs` runs generated code on a separate interpreter written
from the LLVM Language Reference: on integers, on pointers (`null`,
string literals as the addresses of global constants, `icmp eq ptr`),
and on a memory of bytes (`getelementptr inbounds`, `load` and `store`
of `W / 8` bytes, pointers stored as addresses). That interpreter
reports `sdiv`'s undefined cases, and accesses outside the object at
the pointer or not aligned to a word. It is in the test-only crate
`tiger-testkit`, with the interpreter of the IR, the runtime and the
random programs that these tests use, so that the tests of the other
crates can use them too. The
test compares its results with the IR on random straight-line programs
in all four modes. If the `select` that keeps `-1` away from `sdiv` is
removed, the test reports `sdiv overflow`. Another test runs
control-flow graphs of random structured programs (nested loops,
`break`s out of one or two loops, loops that only a `break` or the fuel
ends) and checks each claim of `theorem_cfg_correct` against the IR,
with several fuels. It fails if the `while` block's branch targets are
swapped, or if `Break(n)` always leaves the innermost loop. Both random
tests, and a hand-written one, fail if a string literal is compiled as
`null`, or if a comparison of pointers compares its left operand with
itself.

Three more tests call the runtime. Both interpreters call one runtime,
written from `RUNTIME_SPEC.md`, on the characters of strings and the
outside world; each side reads strings from its own memory, and LLVM's
from the bytes the ABI lays out (a length word, then the characters).
LLVM's allocator takes each string's bytes from a cap and runs out of
memory when it is reached, and its interpreter checks each call against
the function's declaration. The random test runs well-typed programs of
calls, moves of integers and of strings, with input to read and often a
small cap; it compares the end (including `exit` and the library's
faults), the events, the input left, the temporaries and the heap, and
checks that LLVM runs out of memory only under a cap and with a prefix
of the IR's events. Hand-written tests check the output before a fault
and before an `exit`, the arguments before the runtime's checks,
`getchar` at the end of the input, `nil` read as `""`, and running out of
memory after some output. The tests fail if a call drops its result,
passes its operands in another order, computes an argument into a
register an earlier one is in, puts a string into an integer register, or
passes `null` for a string. The random control-flow graphs call the
runtime in loops too: their events must match when the run ends, be a
prefix of the IR's when the graph runs out of fuel, and get past the
IR's, with more fuel, when the IR runs out of fuel.

Three tests call Tiger functions. Both interpreters give a call a new
frame and the caller its own back on return; the LLVM one also checks
each call against the callee's parameters and result, and uses one
counter of fuel for the jumps and calls of the whole run. Hand-written
tests check recursion (`fact`), mutual recursion, a function that returns
a string it builds by recursion, that the callee's temporaries are not
the caller's, and functions whose result needs registers its body does
not use, one of them reading a temporary nothing sets. Another one checks
each way a callee can end the caller: a fault in the body or in the
result, `exit`, recursion that never ends (out of fuel on both sides,
with a prefix of the IR's events, getting past them with more fuel) and
want of room. The random test runs well-typed programs (checked with
`check_shapes`) of up to three functions that call each other and
themselves, a counter bounding the depth, with loops, `break`s, output
and strings, and checks each claim of `theorem_cfg_correct` against the
IR with several fuels. The tests fail if a call drops its result, a
pointer parameter is bound to an integer register, a result is computed
as `0`, the scratch base leaves out the result's temporaries or the
result's scratch registers start below it, every function is compiled as
the first, or a call returns to its own block.

Two tests compile whole programs with `compile`, and start both sides
from the program's start state, each with its own string literals (the
LLVM side with the compiled program's). One runs a program of the
functions above through every list of passes. The random one generates
well-typed programs (checked with `check_shapes`) with up to three
functions, compiles them with random passes (which change the code of
about 40% of them), and checks each claim of `theorem_compile_correct`
against the unoptimised source: for each fuel, whatever the compiled
program does, the source does with some fuel, and the other way round.
The tests fail if `compile_prog` drops the string literals or compiles
the main statement as `Nop`.

Three tests create records and arrays. LLVM's `alloc_record` fills the
new block with junk, so the code must not rely on what it leaves there.
The random test runs well-typed programs that create records and arrays
(some of negative or large length, some under a small cap) and read and
write them; it compares the end, the temporaries and the heap.
Hand-written tests check a record whose field is its own target
(`x := {11, 21, x}` keeps the old `x` in the field), the fields before
the record, the length and value before the check of the length,
reading back elements, and that empty records are distinct, not `nil`,
and take a word each. They fail if a field is not stored, the record is
put into `x` before the stores, the field offsets are a word off, `x` is
not set, `alloc_record` is asked for a word too few, or an array of
integers is made with `init_array_ptr`.

Two more tests read and write memory. Both start the IR and LLVM from
the same blocks, which the test lays out itself by the ABI. The random
one runs well-typed straight-line programs, checked with `check_stm`
against a certificate with a list record, an array of integers and an
array of records, and compares the temporaries, the faults and the heap.
A hand-written one checks the faults' order (the index before the `nil`
check, the place before the stored value) and reading back what was
stored. Both fail if the element offset leaves out the length, if the
upper bounds guard or the `nil` guard is removed, or if a field's offset
is one word off.

`tests/shape.rs` checks `check_shapes` against the type checker's rules,
one rule at a time: a list type that refers to itself, fields and
elements of the wrong kind or type, `nil` for arrays and strings,
comparisons of two record types with the same fields or of strings, the
library's strings, and calls against the types of the function. It also
checks a program as lowering would produce it, before and after
`optimize_prog` in all four modes, which the proofs now guarantee. The
tests fail if `nil` is given the array types, strings may be compared as
pointers, records have elements, `Array` takes a pointer, the library's
pointers are not strings, or a function's parameters are not checked
against its certificate.

## Limitations

- The IR covers Tiger's values (integers, strings, records, arrays),
  structured control flow, calls of Tiger functions and the runtime
  library. Variables of enclosing functions and escaping variables are
  lowering's job: it passes them as arguments or in records, so the IR
  needs nothing for them. There is no lowering from the checked AST yet.
- Codegen covers integer and pointer code, loads and stores, structured
  control flow, the creation of records and arrays, and calls of the
  runtime library and of Tiger functions, and compiles whole programs.
  The theorems stop at the main graph's `ret`: the runtime's entry, which
  flushes the output and exits, is the runtime's (trusted, like the
  rest of it). The emitter from the model to inkwell is not written yet:
  it will be its own crate, `tiger-codegen`, on LLVM 22 at first.
- The model has no bound on the depth of calls; a deep recursion can
  overflow the stack of the real program (`RUNTIME_SPEC.md` §6).
- The IR's memory is unbounded; the LLVM model has the runtime's cap,
  and the theorems allow its run to end for want of memory, with a prefix
  of the IR's events. They do not say that a large enough cap avoids it:
  the model's allocator decides that. The stack is a resource assumption
  (`RUNTIME_SPEC.md` §6).
- The trusted base is Verus/Z3, the `vstd` axioms, the claim that
  `src/sem.rs` describes the intended semantics, the model of LLVM in
  `src/lir.rs`, and the claim that the runtime implements its contract
  there (`rt_contract`).
