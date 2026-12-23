# A table that is searched by halves

18 methods and a `receive`. `tx_dispatch dispatch [..] hybrid 4 receive topUp`
in [Main.lean](formal/Main.lean) asks for the first four one after another and
finds the other 14 by comparisons of the selector. Which half a method is in
follows from its selector alone. A method with a call and one with a loop are
among the 14, so arms after a call and the back edge of a loop lie inside a
leaf.

`Verified.bytecode` and `Verified.encodedCall` are the statements that a table
without `hybrid` has. The first says that the runtime does what `route` over
the list `dispatch.methods` does, so the order of the search is nothing to
read. It says nothing of gas.

[Negative.lean](formal/Negative.lean) changes a comparison in the runtime: its
pivot by one, `LT` into `GT`, its jump into that of another branch and the
place of its operands. The check of the table refuses each and passes the
original. It also has the tables that `hybrid` refuses. `make check` runs each
method once in revm, `receive`, and selectors next to those of the table
([test](../../evmrun/tests/hybrid.rs)).

What a search costs beside a table in order is measured on the 32 methods of
[tests/wide](../wide/README.md#a-hybrid-table).
