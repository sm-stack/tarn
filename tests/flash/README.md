# Bytes in a callback

A flash lender as in ERC-3156. [Main.lean](formal/Main.lean) sends the `bytes`
that came with a loan on to the borrower, after four words, and checks the word
that the standard asks for. The token and the borrower are declared with
`interface!`, whose stubs compute the selectors and check the answers. It has no
lock and no list of tokens, so it is no lender to deploy.

`make check` proves the runtime, refuses the changed codes of
[Negative.lean](formal/Negative.lean) and runs it in revm
([test](../../evmrun/tests/flash.rs)):

| Case | What is compared |
| --- | --- |
| 0 to 1000 bytes, with clean and with dirty padding in the calldata | The whole calldata of the callback, which has zeros for the padding |
| An offset into the head, off a multiple of 32 or past the end | A revert without data |
| A length past the end of the calldata, padding that is cut off | A revert without data |
| Another answer than the standard's | `NotAccepted()` |

[tests/foundry](../foundry/README.md) has a borrower and token written in
Solidity. That
the callback's calldata is Solidity's encoding is what these tests say. The
theorem says which bytes it is: `callData`, the bytes of the calldata and
zeros.
