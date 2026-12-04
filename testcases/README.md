# Tiger test programs

Twelve valid Tiger programs, and 19 cases that run them, each with the
input it reads and the output it must write. The programs follow the
Tiger manual (Appel, appendix A). Each is a whole `let ... in ... end`
that uses only Tiger's standard library, so those that print integers
define their own `printint`.

```text
testcases/
  algorithms/    programs that read no input
  interactive/   programs that read standard input
  fixtures/      the input (.in) and the expected output (.out) of the cases
  cases.json     the cases
```

## Programs

In `algorithms/`:

- `quicksort.tig`: in-place quicksort with Lomuto partitioning, on
  negative values and duplicates, and on empty and singleton ranges;
- `heap_sort.tig`: a max heap, built bottom-up, and heapsort;
- `stack.tig`: a linked stack of records, used again after it is empty;
- `queue.tig`: a circular queue in an array, whose head and tail wrap
  around; inserting into a full queue returns `0`;
- `priority_queue.tig`: a min heap of tasks, first in first out among
  equal priorities;
- `graph_traversal.tig`: depth-first and breadth-first search on
  adjacency lists, with a cycle and an isolated vertex;
- `greedy_activity.tig`: activity selection by finish time, on half-open
  intervals;
- `dp_knapsack.tig`: the 0/1 knapsack, with a one-dimensional table;
- `dp_lcs.tig`: the longest common subsequence, and its reconstruction.

In `interactive/`, each flushing its output before it reads:

- `integer_stats.tig`: reads integers up to `q` or the end of the input,
  and prints their count, sum, minimum, maximum and integer mean;
- `calculator.tig`: reads `integer operator integer`, with whitespace
  between the three, until `q` or the end of the input; division
  truncates toward zero;
- `todo_list.tig`: reads a command per line: `add TEXT`, `list`,
  `done ID` or `quit`.

The programs accept integers in `[-10000, 10000]` only, and the
statistics at most 1000 of them, so that every result fits in 32 bits,
the width of an integer on SPIM. Invalid input gets an error message, and
the program goes on.

## Cases

`cases.json` lists the cases, with paths relative to `testcases/`:

| Field    | Meaning                          |
|----------|----------------------------------|
| `name`   | the name of the case, unique     |
| `source` | the program                      |
| `stdin`  | its input; empty if left out     |
| `stdout` | the output it must write         |

The values hold no brace, comma or colon: the tests read the file without
a JSON parser.

A case gives its program the bytes of its input on standard input, which
is then closed, so that the program sees the end. The program must exit
with code 0 and write its `.out` file byte for byte. That is standard
output only, without a terminal's echo of the input, so a prompt can share
a line with the output after it.

Some inputs are odd on purpose: `todo_list_crlf.in` has CRLF line ends,
`integer_stats_eof.in` ends without a newline, and the `_empty` inputs are
empty.

## Tiger in these programs

- The initial value of an array is evaluated once, so each row of the
  LCS table is allocated on its own.
- `getchar()` gives `""` at the end of the input.
- Tiger has no `\r`: a carriage return is `\013`.
- `&` and `|` short-circuit, so they guard the calls of `substring`.
