# What event! and interface! write of bytes and arrays

The events and the calls are those of Safe v1.4.1, or have their shapes. The
methods do nothing but log or call, so that what is measured is the encoding.

| Method | What it writes | From |
| --- | --- | --- |
| `setup` | a log with an array of addresses between words | `SafeSetup` |
| `execute` | a log with two `bytes` among words, one of them a `uint8` | a shorter `SafeMultiSigTransaction` of SafeL2 |
| `batched` | a log with an indexed `bytes4` and two arrays | |
| `approved` | a STATICCALL with two `bytes`, answered with a `bytes4` | `isValidSignature` of a contract that signs |
| `knows` | a STATICCALL with a `bytes4` | `supportsInterface`, which `setGuard` asks |
| `quote` | a STATICCALL with two arrays of words | |
| `noted` | a STATICCALL with one `bytes`, twice, the second as `tryCall` | |
| `batch` | a call with two arrays and `bytes` | |
| `pay` | a call with a `uint8` and an array of addresses | |

`Verified.bytecode` says that the runtime does what `dispatch` in
[Main.lean](formal/Main.lean) does, for calldata of any length. What the macros
mean without the macros is stated by `rfl` in
[the tests of the library](../../formal/Test/Tx/Interface.lean). That the bytes
are what Solidity's `abi.encode` gives is tested here and not proved.

[The test in revm](../../evmrun/tests/encode.rs) runs the bytes with arrays and
bytes of many lengths, with words that are no address, no `uint8` and no
`bytes4`, and with callees that answer, revert, write in a STATICCALL or have no
code. [The same contract in Solidity](baseline/src/Encode.sol) runs beside them
for the 33 calls that succeed, whose results and logs have to be the same, and
for calls that revert, whose data has to be the same. The gas is that of the 33.

## What it costs

Execution gas under Osaka, printed by the test, with what the callee takes. solc
is 0.8.34 with `via_ir`, as [foundry.toml](baseline/foundry.toml) says. Tarn is
built for 2,000 runs.

| Call | Tarn | solc, 2,000 runs | solc, 999,999 runs |
| --- | ---: | ---: | ---: |
| setup, 0 owners | 2,938 | 3,071 | 3,044 |
| batched, twice 0 words | 2,924 | 3,119 | 3,116 |
| quote, twice 0 words | 3,477 | 3,757 | 3,724 |
| batch, twice 0 words and 32 bytes | 3,878 | 4,147 | 4,108 |
| pay, 0 addresses | 3,304 | 3,746 | 3,716 |
| setup, 3 owners | 3,973 | 4,253 | 4,190 |
| batched, twice 3 words | 4,745 | 5,087 | 5,048 |
| quote, twice 3 words | 3,513 | 3,793 | 3,760 |
| batch, twice 3 words and 32 bytes | 4,163 | 4,579 | 4,504 |
| pay, 3 addresses | 3,571 | 4,160 | 4,094 |
| setup, 10 owners | 6,388 | 7,011 | 6,864 |
| batched, twice 10 words | 8,995 | 9,680 | 9,557 |
| quote, twice 10 words | 3,598 | 3,878 | 3,845 |
| batch, twice 10 words and 32 bytes | 4,829 | 5,589 | 5,430 |
| pay, 10 addresses | 4,194 | 5,126 | 4,976 |
| execute, twice 0 bytes | 3,340 | 3,613 | 3,580 |
| approved, twice 0 bytes | 3,467 | 3,895 | 3,856 |
| noted, 0 bytes | 3,410 | 4,165 | 4,126 |
| execute, twice 32 bytes | 3,864 | 4,137 | 4,104 |
| approved, twice 32 bytes | 3,479 | 3,907 | 3,868 |
| noted, 32 bytes | 3,419 | 4,174 | 4,135 |
| execute, twice 1,024 bytes | 20,118 | 20,392 | 20,359 |
| approved, twice 1,024 bytes | 3,860 | 4,289 | 4,250 |
| noted, 1,024 bytes | 3,700 | 4,456 | 4,417 |
| knows | 2,939 | 3,415 | 3,385 |

The runtimes have 2,798, 2,970 and 3,563 bytes. The test prints more lengths, and
fails if a call costs as much as with solc. One more owner in `setup` costs 345
gas here and 394 and 382 there, of which the log takes 256 for its bytes.
