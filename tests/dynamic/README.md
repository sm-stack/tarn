# Arrays and bytes of any length

But for `getOwners`, which is Safe's, the contract does nothing useful.

| Method | What it takes | What it writes |
| --- | --- | --- |
| `total` | slots of storage, read one at a time | the sum of their words |
| `fill` | slots of storage and a word that goes to each | storage |
| `extSloads` | slots of storage | returns the word of each |
| `getOwners` | nothing | returns a linked list of storage |
| `balances` | addresses | returns what each account holds |
| `announce` | addresses | a log of them |
| `note` | `bytes` | a log of them |
| `digest` | `bytes` | their hash |
| `digestPart` | `bytes` and a part of them | the hash of the part |
| `part` | the same | returns the part |
| `wordOf` | `bytes` and an index | returns the word there |
| `twice` | two `bytes` | returns both |
| `ask` | a contract and two `bytes` | calls it with both |

`Verified.bytecode` says that the runtime does what `dispatch` in
[Main.lean](formal/Main.lean) does, for calldata of any length. The exported
ABI and interface have `bytes32[]` as the source does. `Verified.encodedCall`
speaks of the words of the array and not of their type. That the bytes are what
Solidity's `abi.encode` gives is tested here and not proved.

[The test in revm](../../evmrun/tests/dynamic.rs) runs the bytes, and beside them
[the same contract in Solidity](baseline/src/Dynamic.sol), whose results and
logs have to be the same.

## What it costs

Execution gas under Osaka, printed by the test. solc is 0.8.34 with `via_ir`, as
[foundry.toml](baseline/foundry.toml) says. Tarn is built for 2,000 runs.

| Call | Tarn | solc, 2,000 runs | solc, 999,999 runs |
| --- | ---: | ---: | ---: |
| `extSloads`, no slots | 371 | 829 | 820 |
| `extSloads`, 10 slots | 22,451 | 24,820 | 24,811 |
| `extSloads`, 100 slots | 221,191 | 240,812 | 240,803 |
| `getOwners`, 3 owners | 11,357 | 12,310 | 12,295 |
| `getOwners`, 10 owners | 27,275 | 29,342 | 29,313 |
| `balances`, 10 addresses | 2,773 | 5,286 | 5,277 |
| `announce`, 1 address | 2,093 | 2,133 | 2,130 |
| `announce`, 10 addresses | **5,621** | 5,571 | 5,568 |
| `ask`, twice 32 bytes | 3,713 | 3,960 | 3,945 |
| `twice`, twice 32 bytes | 847 | 1,609 | 1,588 |
| `note`, 32 bytes | 1,990 | 2,046 | 2,040 |
| `digest`, 32 bytes | 474 | 685 | 676 |
| `digestPart`, half of 32 bytes | 592 | 1,169 | 1,160 |
| `part`, half of 32 bytes | 628 | 1,119 | 1,107 |
| `wordOf`, 100 bytes | 543 | 758 | 755 |

A turn of `announce` costs 10 gas more than solc's, which is more than the rest
of the call saves from the sixth address on. Nothing is simplified while a
buffer is open, so each turn tests the index against the length twice and masks
the address again after its test. The topics of `announce` and `note` are written
by hand. `event!` reads the addresses first and then copies them all, which
[tests/encode](../encode/README.md) measures.
