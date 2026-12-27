# Bytes on one side of an `if`

Where both sides of an `if` go on, what follows is compiled once
([paths that meet](../../formal/Tarn/Tx/DESIGN.md#paths-that-meet)). Here a side
also opens a buffer: it hashes bytes of any length, sends them or logs them. A
guard that is called only where there is one has this shape.

`tell` in [Main.lean](formal/Main.lean) has two such `if`s, one inside a side of
the other. Two rules meet in it:

- `Flow.lands` in [Join.lean](../../formal/Tarn/Tx/Join.lean) says that a side
  with an open buffer binds only words of its own, so that what follows cannot
  tell which side ran. The buffer has to be closed before the sides meet.
- After the inner `if` the stack has two copies of `x`, and either can be the
  one that the join keeps. The search in
  [Generate.lean](../../formal/Tarn/Tx/Generate.lean) tries both, and goes
  through the first side again for the second one.

`mark` hashes its bytes where they are exactly 64. That test is all that bounds
their number: `learn` in [Narrow.lean](../../formal/Tarn/Tx/Narrow.lean) takes
the bound from it, and the check that `CallArray.bytes` makes is left out.

`join_after = 0` in [Tarn.toml](Tarn.toml) makes a join of each `if`, however
little follows it. Without it the method is short enough to be written out for
each side.

[Statements.lean](formal/Statements.lean) proves the runtime. `make check` also
runs `tell` in revm with 0 to 200 bytes on each of the three ways and with a
callee that reverts, and `mark` with 63 to 96 bytes ([test](../../evmrun/tests/sides.rs)).
