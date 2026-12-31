# ML-DSA-44 against Fireblocks

[Lean source](src/Main.lean) · [Manifest](Tarn.toml) · [All benchmarks](../README.md)

The verified kernel occupies **21,980 bytes** in one contract. The seed
call costs **1,174,407 gas** through the [483-byte adapter](TarnVerifier.sol).
Tarn used less gas than Fireblocks on 70 of 100 known-answer calls, saving
1,228,325 gas in total (0.71%).

| Forge execution gas | Tarn | Fireblocks |
| --- | ---: | ---: |
| Seed including adapter | 1,174,407 | 1,217,945 |
| KATs 0–24 | 32,794,930 | 33,696,923 |
| KATs 25–49 | 39,497,555 | 39,997,393 |
| KATs 50–74 | 46,188,595 | 46,294,257 |
| KATs 75–99 | 52,872,317 | 52,593,149 |
| **100 calls including adapter** | **171,353,397** | **172,581,722** |

Without the adapter, the Forge seed call uses **1,167,893 gas**. In revm,
[KAT 11](fixtures/kat11.bin) uses 1,301,507 gas and
[KAT 43](fixtures/kat43.bin) uses 1,651,948 gas.

Runtime SHA-256 is `e52abdeb669759ac3576708b7343195b87a6db42696a3192518e8085732894a7`.

All imperative functions use `tarn_do`.
SHAKE uses `ByteSwap.reverse256`. Both the Keccak round constants and
packed roots use `table!`, which generates `roundConstants_lt` and `roots_lt`.
The radix-4 loops compute successive indices by adding the stage stride
and mask all four indices to expose their eight-bit bounds.

[`reverse5`](src/Decode.lean) reverses four five-byte windows in parallel
at 51-bit spacing, and the six `&&& (N-1)` index masks in the
[radix-4 butterflies](src/Ntt.lean) expose the eight-bit index bounds.

The ordered entry `dispatch` lifts `verify` into a transaction.
[Statements.lean](src/Statements.lean) joins the generated proof shards
with `tx_segments` and checks the dependencies of `Verified.bytecode`
against `[propext, Quot.sound]`. Only the kernel has a compilation
proof. Both implementations require an authenticated 20,545-byte prepared
key contract. Measurements exclude registration, key preparation and deployment.

## Reproduce

Run from the repository root with Rust, elan and Foundry installed.

```sh
export LEAN_NUM_THREADS=1 CHECK_JOBS=1 CARGO_BUILD_JOBS=2 RAYON_NUM_THREADS=2
cargo build --release --workspace
export PATH="$PWD/target/release:$PATH"
cd benchmarks/mldsa
tarn build
tarn audit
forge test --threads 1 -vv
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
