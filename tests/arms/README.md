# A word that both sides of an `if` compute

If both sides of an `if` compute the same word, the optimizer does it once,
before the `if`. If one side has a call before that word, the call answers with
the word already on the stack. The checker accepts this only if the witness lists
the word before the answer (`fresh` in
[Graph.lean](../../formal/Tarn/Tx/Graph.lean)). Each method in
[Main.lean](formal/Main.lean) that pays has such a word:

- `payBoth` makes two payments, each on one side of its own `if`. The second
  one repeats the selector and the shifts of the first.
- `payHigh` shifts one word on both sides, on one of them after a payment.

Without the rule the search ended with code that Lean refused:
`read Tarn.Tx.DAG.Read.slot 32 at PC 546`. [layout.md](../../docs/design/layout.md#the-place-of-a-word-in-the-witness)
says what the optimizer does now.

`sum` has a loop, so the build tries the schedules for loops as well. The two
methods without a loop have over 64 bytes and do not get the widest of them.

[Statements.lean](formal/Statements.lean) proves the runtime. `make check` also
runs it in revm with tokens that answer true, false, 2 or nothing, or fail
([test](../../evmrun/tests/arms.rs)).
