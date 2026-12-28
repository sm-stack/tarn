# A word of a join that nothing reads

[moveOf](formal/Main.lean) is the end of a step of a swap with three results, and
its caller takes two. Each `if` becomes one [join](../join/README.md), and the
word that one of them has for the third result is read by nothing.

The optimizer leaves such a word on no stack. The search for the witness wanted a
slot for it at the end of each side and gave up: `no words at the join`, or
`no words for the join` where a side ends in a JUMP. The names of such a word now
go from both sides before the code is checked
([What is known on the way](../../formal/Tarn/Tx/DESIGN.md#what-is-known-on-the-way)).

[Statements.lean](formal/Statements.lean) proves the runtime for every calldata
and storage. [Negative.lean](formal/Negative.lean) has changed codes that the
checker refuses, and `make check` runs every way through the `if`s in revm
([test](../../evmrun/tests/unread.rs)).
