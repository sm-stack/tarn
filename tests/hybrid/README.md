# A table that is searched by halves

18 methods, a `receive` and a `fallback`, as a wallet has them. The list of
`tx_dispatch` in [Main.lean](formal/Main.lean) says nothing of an order. The
build asks for the four methods with a weight in [Tarn.toml](Tarn.toml) first,
the heaviest before the others, and finds the other 14 by comparisons of the
selector: 5 forks, with two or three methods after the last one. Which half a
method is in follows from its selector alone. Arms after a call and the back
edge of a loop lie inside a leaf.

What no method takes runs `handle`, from every leaf. It branches and calls, and
is in the code once: the table and the fallback are a branch of the source and
what follows it, and each leaf without a method jumps there.

`Verified.bytecode` and `Verified.encodedCall` are the statements that a table
asked in order has. The first says that the runtime does what `route` over the
list `dispatch.methods` does, so the order of the search is nothing to read. It
says nothing of gas.

[Negative.lean](formal/Negative.lean) changes a comparison in the runtime: its
pivot by one, `LT` into `GT`, its jump into that of another branch and the
place of its operands. The check of the table refuses each and passes the
original. It also changes the order that the build proposed: two selectors in each
other's place, a selector that is no method's, a method left out, asked for
twice or with the arm of another, a pivot that sends a method to the half that
does not have it, and a leaf or all of them without the fallback. `asked_same`
takes none of them.

[ends](ends/formal/Main.lean) has nine methods and a fallback that sends all of
calldata on. The methods end in each way that there is: with no result, with a
word, with bytes that a log, a return or a revert takes. In the flow that is
checked bytes that end a call have a `pass` after them, as a call that no method
takes has. That one never runs, and the fallback stands behind the other alone.
Its [Negative.lean](ends/formal/Negative.lean) lets a method go on to the fallback.

[last](last/formal/Main.lean) has seven methods and no fallback, and the last of
them goes several ways: an `if` with a return, and a loop with a `break` and an
`if` in its turn. The build finds it by halves as the others. Its
[Negative.lean](last/formal/Negative.lean) turns the ways of that method around
and leaves the method out.

[zero](zero/formal/Main.lean) has eleven methods, one with the selector `0x00000000`,
with a `receive` and a `fallback`. The reader has a comparison with 0 as an
`iszero`, and so has the table that is searched by halves. The fallback asks of a
word from storage whether it is 0, which is no test of the table.
Its [Negative.lean](zero/formal/Negative.lean) lets the test ask of the size of the
calldata, of the value and of the node before the selector, turns its ways around
and leaves the method out.

[zero/split](zero/split/formal/Main.lean) is a smaller contract with that selector over a
limit made up in the Makefile. It is built and proved twice: with the method first in
the table, where it stays in the router, and inside the table, where it leaves for the
facet.

`make check` runs each method once in revm, `receive`, and selectors next to
those of the table, with a handler and without
([test](../../evmrun/tests/hybrid.rs)). There the model that the build chooses
by, 22 gas for each test on the way to a method, is held to what each call pays
for its tests. One JUMPDEST at the start of a half, 1 gas, is not in the model.

What a search costs beside a table in order is measured on the 32 methods of
[tests/wide](../wide/README.md#in-the-order-of-the-build).
