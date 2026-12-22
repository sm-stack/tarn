# Calls in loops and on one side of a condition

| Method | What it does | When a call fails |
| --- | --- | --- |
| `payAll` | one CALL with value for each pair of two arrays, and an event | all payments are taken back, with the data of the one that failed |
| `payOne` | a CALL with value, and a second one that tells the payee if `tell` | the payment reverts with its data, a payee that does not listen is counted |
| `makeAll` | `count` children by CREATE2, with consecutive salts | none is made, with the data of the one that failed |

`Verified.bytecode` says that the runtime does what `dispatch` in
[Main.lean](formal/Main.lean) does for every answer of every payee and every
number of turns. A payee may call back in the middle of a batch: the theorem
allows any change of the storage then. The theorem says nothing of gas, so a
long batch may run out of it and is then taken back whole.

[Spec.lean](formal/Spec.lean) says what the loops have done when they return:

| Theorem | Claim | Assumed of each answer |
| --- | --- | --- |
| `runtime_payAll` | the amounts add up to what is returned, are booked on top of the `n` there, and are logged in order | it does not lower what is booked below `n` |
| `runtime_makeAll` | `count` children at consecutive salts, and the last of them returned | CREATE2 answers an address with `P` |
| `runtime_books` | no call of this contract lowers what is booked below `n` | the same as for `payAll` |
| `runtime_reentered` | what `runtime_payAll` and `runtime_books` say | it writes this contract's storage only by calling the contract, any number of times and at any depth |

Nothing here takes a lock, so a callee may raise `paid` and may log. The last
row is the third one applied to the contract's own callees
([Reenter](../../formal/Tarn/Tx/Reenter.lean)). That the chain keeps the
assumptions is not proved here, nor is anything said of ether.

A turn leaves a reply in the return buffer that the next turn and the rest do
not read. [Tx design](../../formal/Tarn/Tx/DESIGN.md#the-return-buffer-where-paths-meet)
says why the checker asks for that.

[Negative.lean](formal/Negative.lean) has the changed codes that the checker
refuses. `evmrun/tests/payouts.rs` runs the bytes in revm.
