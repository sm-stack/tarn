# Loops in the turns of loops

The names are of no contract.

| Method | What it needs |
| --- | --- |
| `pairs` | a loop in a loop, which carries two words of the outer one |
| `upTo` | the same with a `break`, after which the turn around it goes on |
| `at_` | for each age asked for, a binary search over checkpoints in storage that ends early, a revert and a log in the turn around it |
| `deep` | three loops, one in another |
| `cut` | three loops with a `break` each, and a write in the innermost |

`push` adds the checkpoints that `at_` reads. [mixed](mixed/formal/Main.lean) has
loops in turns beside other things: an `if` whose sides meet after the inner
loop, two loops in one turn, an address and a flag as carried words, a call in
the innermost turn, and four loops of which two have a way out.

A `break` of a loop that is in no other goes on with what follows the loop, and
the graph has that twice. In a loop inside a turn the graph has it once: the
loop carries a word that says whether a turn leaves, and the check of a turn
that does goes on where the test of the loop leads after the last one. The code
has no such word. It jumps there. The rule is the same at any depth.

A `return` in a turn is refused where it is read, with its message in
[Test/Tx/Nested](../../formal/Test/Tx/Nested.lean). A loop in the turn of one that
writes a list is in [tests/lists](../lists/README.md).

[Statements.lean](formal/Statements.lean) proves the runtime for calldata of any
length and any storage. It says nothing of gas, and the slots of a mapping are
hashes that the theorem takes as a parameter.
[Negative.lean](formal/Negative.lean) has jumps of the innermost and the middle
loop that go to another place, and flows that end a turn with another word, with
too few or too many of them or with those of another loop. The check refuses
each. [Parts.lean](Parts.lean) checks the same witness in parts, as that of a large
entry is. `make check` also runs the runtime in revm
([test](../../evmrun/tests/nested.rs)) against the same loops written in Rust, and
that of mixed too.
