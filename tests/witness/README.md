# Methods whose witness was not found

Each has code that is right and no unusual step, and `tarn build` refused it.
The names are of no contract.

| Method | What it needs |
| --- | --- |
| `asked` | bytes whose length a mask bounds before its test does, sent by a STATICCALL and hashed |
| `pairs` | the count of a list, bounded the same way |
| `either` | a list on one side of an `if`, after the test of its count |
| `deep` | two loops that each write a list, with eighteen words of storage on the stack |

The checker takes a length from a test and never from a mask. `asked` keeps a test
that always holds, since nothing else says it: 23 gas in a method like it. A
count it would take from the mask as well ([tests/counts](../counts/README.md)),
and the test in `pairs` is there for the search. In `either` that test comes before
the `if`, and the search has to know it in both sides. In `deep` a SWAP does not
reach the lowest words. They come up through memory, which must not lie where an
open list is.

[Statements.lean](formal/Statements.lean) proves the runtime for calldata of any
length and every answer of the account called. It says nothing of gas.
[Negative.lean](formal/Negative.lean) has changes of one place in the runtime,
which the check refuses. `make check` also runs the runtime in revm
([test](../../evmrun/tests/witness.rs)) against bytes put together there.
