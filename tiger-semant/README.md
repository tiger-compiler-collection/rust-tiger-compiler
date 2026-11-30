# tiger-semant

Semantic analysis of Tiger programs: type checking, escape analysis, and
lowering to the IR of `tiger-opt`.

`check(&Expr)` checks a parsed program and returns a `CheckReport`:

- `result`: the program's `TypeId`, or its first semantic `Diagnostic`;
- `warnings`: the warnings before the end or before that error;
- `types`: the `TypeStore` that the type IDs refer to.

`report.diagnostics()` gives the warnings, then the error, if any, and
`diagnostic.render(source)` a message with its line and byte column.

`find_escapes(&mut Expr)` sets the `escape` flag of every variable,
parameter, and loop variable: one escapes when a function nested deeper
than its declaration uses it.

`lower(&mut Expr)` finds the escapes, checks the program, and lowers it in
the same pass. When the check succeeds, a `Lowered` holds the `Prog` and
its shape certificate, for `tiger-opt`'s verified checkers `check_prog`
and `check_shapes`; lowering itself is not verified. Nested functions
become functions of the program, and escaping variables live in frame
records on the heap, reached through static links.

## Semantics

The semantics follow the Tiger Language Reference Manual, A.2–A.4, and the
SML `3-type-checker` at commit `82ad3fcd1f3acaba85c2b188e8211812a91c4e82`:
its BREAK bottom type, ERROR top type, warnings, and the order in which it
finds the first error. Record initializers give their fields in
declaration order, as the manual says.

The expected diagnostics in `tests/fixtures/sml/` come from that SML type
checker; see [its notes](tests/fixtures/sml/README.md).

## Development

```sh
cargo check -p tiger-semant
cargo test -p tiger-semant
cargo doc -p tiger-semant --no-deps
```
