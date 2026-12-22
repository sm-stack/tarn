# Calls in loops and on one side of a condition

| Method | What it does | When a call fails |
| --- | --- | --- |
| `payAll` | one CALL with value for each pair of two arrays, and an event | all payments are taken back, with the data of the one that failed |
| `payOne` | a CALL with value, and a second one that tells the payee if `tell` | the payment reverts with its data, a payee that does not listen is counted |
| `makeAll` | `count` children by CREATE2, with consecutive salts | none is made, with the data of the one that failed |

`Verified.bytecode` says that the runtime does what `dispatch` in
[Main.lean](formal/Main.lean) does for every answer of every payee and every
number of turns. A payee may call back in the middle of a batch: the theorem
allows any change of the storage then. Nothing here takes a lock, so nothing
is claimed about what `paid` means after such a call. The theorem says nothing
of gas, so a long batch may run out of it and is then taken back whole.

A turn leaves a reply in the return buffer that the next turn and the rest do
not read. [Tx design](../../formal/Tarn/Tx/DESIGN.md#the-return-buffer-where-paths-meet)
says why the checker asks for that.

[Negative.lean](formal/Negative.lean) has the changed codes that the checker
refuses. `evmrun/tests/payouts.rs` runs the bytes in revm.
