# ML-DSA-44 against Fireblocks

[Lean source](src/Main.lean) · [Manifest](Adder.toml) · [All benchmarks](../README.md)

The verified kernel occupies **19,843 bytes** in one contract. The seed
call costs **1,131,367 gas** through the [483-byte adapter](AdderVerifier.sol).
Adder used less gas than Fireblocks on all 100 known-answer calls, saving
11,990,627 gas in total (6.95%). The previous column uses `520a6bb`.

| Forge execution gas | Previous Adder | Adder | Fireblocks |
| --- | ---: | ---: | ---: |
| Seed including adapter | 1,133,555 | 1,131,367 | 1,217,945 |
| KATs 0–24 | 31,384,446 | 31,310,434 | 33,696,923 |
| KATs 25–49 | 37,318,085 | 37,206,005 | 39,997,393 |
| KATs 50–74 | 43,244,657 | 43,094,729 | 46,294,257 |
| KATs 75–99 | 49,167,538 | 48,979,927 | 52,593,149 |
| **100 calls including adapter** | **161,114,726** | **160,591,095** | **172,581,722** |

The kernel grew by 577 bytes from 19,266 bytes. Without the adapter, the
Forge seed fell from 1,127,041 to 1,124,853 gas. In revm, [KAT 11](fixtures/kat11.bin)
fell from 1,244,875 to 1,241,907 gas and [KAT 43](fixtures/kat43.bin)
from 1,555,819 to 1,550,892.

Runtime SHA-256 is `7a0d3c7c0beabc64c0d91c1968172a676a498506812fc86f32609ae962532a49`.

All imperative functions use `adder_do` with `adder.coreOnly` enabled.
SHAKE uses `ByteSwap.reverse256`. Both the Keccak round constants and
packed roots use `table!`, which generates `roundConstants_lt` and `roots_lt`.
The radix-4 loops compute successive indices by adding the stage stride
and mask all four indices to expose their eight-bit bounds.

Two specialized operations still pay for themselves. In paired builds on
KATs 11 and 43, replacing [`reverse5`](src/Decode.lean) with byte swaps
cost 81,945 and 81,975 extra gas. It reverses four five-byte windows in
parallel at 51-bit spacing. In the previous implementation, removing the six `&&& (N-1)` index masks in
the [radix-4 butterflies](src/Ntt.lean) cost 112,652 extra gas per call
with the same byte-swap variant. The masks expose the index bounds.

Verification passed for **38 proof modules**. The audit matched the kernel
to `Verified.code`, passed both tamper checks and replayed the full proof
with `leanchecker --fresh AuditReplay`. The expanded `verify` entry and
the proof use `[propext, Quot.sound]`. Only the kernel has a compilation
proof. Both implementations require an authenticated 20,545-byte prepared
key contract. Measurements exclude registration, key preparation and deployment.

## Reproduce

The [manifest](Adder.toml) inlines `commitment` to match the measured
kernel and avoid high memory use during export.

Run from the repository root with Rust, elan and Foundry installed.

```sh
export LEAN_NUM_THREADS=2 CHECK_JOBS=2 CARGO_BUILD_JOBS=2 RAYON_NUM_THREADS=2
cargo build --release --workspace
export PATH="$PWD/target/release:$PATH"
cd benchmarks/mldsa
adder test
ADDER_OPT_DIAG=1 ADDER_BUILD_TRACE=1 adder build -j 2 --opt-jobs 2
adder inspect
adder verify -j 2
adder audit -j 2
forge test -vv
```

Read the named execution logs from `forge test -vv` and sum the four
25-call batches for the corpus totals. Leave off `--gas-report` to
reproduce the seed measurement because gas reporting can reset account warmth.

All 15 [Forge tests](test/MlDsa.t.sol) passed against the
[Fireblocks implementation](fireblocks/) in pure mode with an empty context.
The [checked-in vectors](test/vectors/) include the 100 known answers,
eight valid ACVP cases and 15 invalid ACVP cases. Tests also cover SHAKE
padding, malformed hints, norm boundaries, changed inputs and kernel substitution.

To regenerate the calls and test shards, check out [Fireblocks](https://github.com/fireblocks-labs/evm-ml-dsa-verifier/tree/cca262b537a5ac2ee55efb427e5c61de0308e566)
at `cca262b537a5ac2ee55efb427e5c61de0308e566` and run
`cargo run --release -p bench -- mldsa-fixtures /path/to/evm-ml-dsa-verifier`.
The [Rust generator](../../tools/bench/src/mldsa.rs) prepares public keys and
reproduces the deterministic seed and padding cases.
