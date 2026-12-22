# Questions about accounts, gas and blobs, and the end of a contract

One method for each instruction. The contract does nothing useful.

| Method | Instructions | Returns |
| --- | --- | --- |
| `account` | BALANCE, EXTCODESIZE, EXTCODEHASH | the three answers |
| `code` | one EXTCODECOPY of three words | the words and a hash of two of them |
| `twice` | two EXTCODECOPY around a store | the word before and after |
| `blob` | BLOBHASH | the hash, zero past the last blob |
| `meter` | GAS, SSTORE, GAS | both readings |
| `close` | SELFDESTRUCT | nothing |

`Verified.bytecode` says that the runtime does what `dispatch` in
[Main.lean](formal/Main.lean) does for every answer. A question is asked
once for each instruction that runs. EXTCODECOPY of an account that `codeAt`
has code for asks nothing, and the theorem covers both cases. It does not say
which answers a chain can give, how much gas is left, or whether the account
is deleted at the end of the transaction. The
[bridge](../../bridges/ethlib/README.md) has what Osaka says of each.

[Negative.lean](formal/Negative.lean) has the changed codes and sources that
the checker refuses. `evmrun/tests/evm.rs` runs the bytes in revm, with a
delegated account (EIP-7702), blobs, and a SELFDESTRUCT in the transaction
that made the contract and in a later one (EIP-6780).
