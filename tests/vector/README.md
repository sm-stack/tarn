# Arrays of fixed length in storage

`Vector T n` of `storage!`, which is `T[n]` of Solidity, with the elements that
it may have.

| Field | Element | Used by |
| --- | --- | --- |
| `observations : Vector Observation 65535` | the packed struct of Uniswap V3's oracle, one slot | `observe` writes all four members in one SSTORE, `grow` one of them in a loop |
| `weights : Vector U256 8` | a word | `shift`, and `fill`, whose index is the counter of a loop |
| `guardians : Vector Address 5` | an address, alone in its slot | `appoint` |
| `checkpoints : Vector Checkpoint 4` | a struct of two slots | `vote` writes the second slot and half of the first |
| `last : U128` | none: it lies behind them | `mark`, with indices that are numbers |

`Verified.bytecode` says that the runtime does what `dispatch` in
[Main.lean](formal/Main.lean) does. [Spec.lean](formal/Spec.lean) proves for
every caller, state and index that `appoint` and `vote` change the slots of the
element they name and no other slot of the account, and that an index past the end
reverts with Panic(0x32). [Negative.lean](formal/Negative.lean) has declarations
with another length or stride whose fields start where they did, and the lock
takes none of them. The oracle's sums are not here: `observe` stores what it is
given.

[The test in revm](../../evmrun/tests/vector.rs) compares
[storage.lock.json](storage.lock.json) with the layout that solc gives for
[the same contract](baseline/src/Ring.sol), writes elements into a storage whose
slots are all taken and compares all of it, goes round the end of the ring, and
tries indices from the length up to 2^256 - 1. That solc puts the elements where
Tarn does is tested here and not proved.

## What it costs

Execution gas under Osaka, printed by the test. solc is 0.8.34 with `via_ir`, as
[foundry.toml](baseline/foundry.toml) says. Tarn is built for 2,000 runs.

| Call | Tarn | solc, 2,000 runs | solc, 999,999 runs |
| --- | ---: | ---: | ---: |
| observe | 29,082 | 29,527 | 29,521 |
| grow, by 1 | 27,593 | 27,668 | 27,662 |
| grow, by 5 | 116,429 | 116,500 | 116,482 |
| grow, by none | 2,298 | 2,391 | 2,388 |
| observations | 2,341 | 2,384 | 2,381 |
| observations, past the end | 163 | 191 | 182 |
| weights | 2,253 | 2,448 | 2,445 |
| weights, past the end | 162 | 344 | 335 |
| shift | 10,297 | 10,515 | 10,512 |
| shift, more than there is | 2,317 | 2,543 | 2,534 |
| fill, 1 word | 22,577 | 22,707 | 22,704 |
| fill, 8 words | 178,208 | 178,625 | 178,622 |
| guardians | 2,280 | 2,517 | 2,514 |
| appoint | 22,301 | 22,394 | 22,391 |
| vote | 27,439 | 27,523 | 27,517 |
| checkpoints | 4,449 | 4,633 | 4,630 |
| mark | 66,504 | 66,646 | 66,640 |

The runtimes have 1,789, 1,725 and 2,255 bytes: ours is the larger one beside
solc for 2,000 runs. The test fails if a call costs as much as with solc.
