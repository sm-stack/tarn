# The standard modules together

A locker of one token. [Main.lean](formal/Main.lean) keeps an owner and a flag
in one slot, takes a lock around whatever calls the token, and takes tokens
that answer with nothing. It is made of the three modules of
[Tarn.Tx.Std](../../formal/Tarn/Tx/Std.lean), and declares every field, error,
event and method itself. A token that takes a fee, or whose balances move by
themselves, breaks its books, so it is no locker to deploy.

[Spec.lean](formal/Spec.lean) proves of the source of `Verified.bytecode`, from
the lemmas of [Tarn.Tx.StdProof](../../formal/Tarn/Tx/StdProof.lean):

| Theorem | What it says |
| --- | --- |
| `setPaused_ends` | For the owner the flag alone changes. Anyone else is refused with the error and their address |
| `transferOwnership_result` | After a transfer that returned, the caller was the owner and the one named is, who is not zero. The flag stays |
| `deposit_reentered`, `withdraw_reentered` | While the lock is taken either method reverts and asks nothing |
| `withdraw_ends` | A withdrawal that returned took the amount from the credit and the total, which had it, and gave the lock back |

`withdraw_ends` assumes `Locked`: while the lock is taken, no call changes the
storage. It also assumes that the hashed slot of the credit is not that of the
total. Nothing here says that the token moved anything, or that the sum of all
credits is the total.

`make check` also refuses the changed codes of
[Negative.lean](formal/Negative.lean) and runs the bytecode in revm
([test](../../evmrun/tests/std.rs)):

| Case | What is compared |
| --- | --- |
| The constructor, with and without an owner | The code, the storage, the event and the error |
| Another caller, the owner, the owner before | The error with the address, and both fields of the shared slot |
| A token that answers with 1, nothing, 0, 2 or 31 bytes, reverts or has no code | What the call ends with, and that the books change only for the first two |
| What the token is sent | The calldata of `transfer` and `transferFrom`, byte for byte |
| A token that calls back | Every method under the lock refuses, and the lock is free for the next call |
