# What a relayer is paid back

Four methods whose names and order are of no contract. `refund` in
[Main.lean](formal/Main.lean) has the sums of the payment in Safe's
`execTransaction`: the gas used since the start and a base, at the price of the
transaction or a limit, whichever is less. The others have bytes and lists
beside a loop or an `if`:

- `stamp` hashes the same bytes of the calldata before a loop and in each turn.
  That they are fewer than 2^64 is tested once, before the loop. `checkFrom` in
  [Flow.lean](../../formal/Tarn/Tx/Flow.lean) gives a turn what was known before
  the loop, less what may depend on the index or a carried word.
- `refund` reads GAS and GASPRICE as words with `Word256.ofNat`, takes them in
  checked sums, and picks the gas of a call by an `if` between two numbers.
- `left` has such a word on both sides of an `if`, and uses it after them.
- `close` writes a list in a loop on either side of an `if`. One side reads and
  checks a word before it hashes the list, the other logs a list and sends
  another one. What follows is compiled once.

`join_after = 0` in [Tarn.toml](Tarn.toml) makes a join of each `if`, however
little follows it.

[Statements.lean](formal/Statements.lean) proves the runtime.
[Negative.lean](formal/Negative.lean) has changes of one place in it that the
check refuses. `make check` also runs it in revm, where the payment is compared
with the gas that the trace counts between the two GAS
([test](../../evmrun/tests/refund.rs)). A loop where a turn leaves another
length for the next one is refused in
[Test/Tx/Buffer](../../formal/Test/Tx/Buffer.lean).
