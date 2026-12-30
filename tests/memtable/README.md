# An array in memory, read and written by an index

The names are of no contract.

| Method | What it needs |
| --- | --- |
| `sort` | an insertion sort in place: a loop in a loop, each reads and writes, and the inner one leaves early |
| `heap` | a heap sort: indexes that are computed, and an `if` in a turn that reads |
| `tally` | amounts added up by an index of the calldata, with a log in a turn and a write to storage at the end |
| `distinct` | a loop over what the table has so far, in the turn that adds to it, and a hash of the table |
| `ends` | indexes that the source names, the size, and words returned |
| `pay` | a call in a turn between a read and a write, and a lock that is freed at the end |
| `least` | a turn that leaves without adding, and two ways that meet when the table is not needed any more |
| `quotes` | a word of a reply that goes into the table, in the turn that adds to it and in one that writes |
| `snapshots` | a table updated below two live lists, hashed with the first and returned with both |
| `overlap` | a zero-filled array beside a table, a live list above both, and a temporary suffix on the table |

A loop builds a table from `#[]` with `t := t.push x` at the end of each turn.
`Array.replicate n 0` uses the same loop to write zero into each cell.
After that, and in a turn before its `push`, `Checked.get t i`
reads a word and `t ← Checked.set t i x` writes one. An index that is not below
the size reverts with `Panic(0x32)`, as in Solidity.

The words lie in memory one after the other, right where the list would that
[tests/lists](../lists/README.md) has. A read is an MLOAD and a write an MSTORE
at 32 times the index past the start, and the check asks for the test of the
index before either. The size never changes after the loop, so nothing that a
later write does can reach what lies behind the table or before it.

[Statements.lean](formal/Statements.lean) proves the runtime for calldata of any
length and every answer of the accounts called. It says nothing of gas, and
nothing of what the source computes: that `sort` puts the words in order is
tested and not proved. [Parts.lean](Parts.lean) checks the same witness in
parts, as a large contract has it checked. [Negative.lean](formal/Negative.lean)
has changes of one place in the runtime, which the check refuses. `make check`
also runs the runtime in revm ([test](../../evmrun/tests/memtable.rs)), both
sorts against the order that Rust gives. What no rule covers is in
[Test/Tx/Written](../../formal/Test/Tx/Written.lean), with the message of each.

[tidy](tidy) checks both orders of a fork with an open list. The arm that
returns it writes a slot. The other arm has a redundant test and returns an
empty list. A third method checks two indices for equality before reading and
writing by the second. The address and the bound must use the same index.
