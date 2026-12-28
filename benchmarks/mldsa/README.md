# ML-DSA-44 against Fireblocks

[Lean source](src/Main.lean) · [Manifest](Tarn.toml) · [All benchmarks](../README.md)

The verified kernel occupies **19,831 bytes** in one contract. The seed
call costs **1,122,535 gas** through the [483-byte adapter](TarnVerifier.sol).
Tarn used less gas than Fireblocks on all 100 known-answer calls, saving
12,873,827 gas in total (7.46%).

| Forge execution gas | Tarn | Fireblocks |
| --- | ---: | ---: |
| Seed including adapter | 1,122,535 | 1,217,945 |
| KATs 0–24 | 31,089,634 | 33,696,923 |
| KATs 25–49 | 36,985,205 | 39,997,393 |
| KATs 50–74 | 42,873,929 | 46,294,257 |
| KATs 75–99 | 48,759,127 | 52,593,149 |
| **100 calls including adapter** | **159,707,895** | **172,581,722** |

Without the adapter, the Forge seed call uses **1,116,021 gas**. In revm,
[KAT 11](fixtures/kat11.bin) uses 1,233,075 gas and
[KAT 43](fixtures/kat43.bin) uses 1,542,060 gas.

Runtime SHA-256 is `c7b13e3fcfc064aec27bc38dcd0de1155e391f21e6764a163e86e139ea8df426`.

All imperative functions use `tarn_do`.
SHAKE uses `ByteSwap.reverse256`. Both the Keccak round constants and
packed roots use `table!`, which generates `roundConstants_lt` and `roots_lt`.
The radix-4 loops compute successive indices by adding the stage stride
and mask all four indices to expose their eight-bit bounds.

[`reverse5`](src/Decode.lean) reverses four five-byte windows in parallel
at 51-bit spacing, and the six `&&& (N-1)` index masks in the
[radix-4 butterflies](src/Ntt.lean) expose the eight-bit index bounds.

Verification passed for **38 proof modules**. The audit matched the kernel
to `Verified.code`, passed both tamper checks and replayed the full proof
with `leanchecker --fresh AuditReplay`. The expanded `verify` entry and
the proof use `[propext, Quot.sound]`. Only the kernel has a compilation
proof. Both implementations require an authenticated 20,545-byte prepared
key contract. Measurements exclude registration, key preparation and deployment.

## Reproduce

The [manifest](Tarn.toml) inlines `commitment` to match the measured
kernel and avoid high memory use during export.

Run from the repository root with Rust, elan and Foundry installed.

```sh
export LEAN_NUM_THREADS=2 CHECK_JOBS=2 CARGO_BUILD_JOBS=2 RAYON_NUM_THREADS=2
cargo build --release --workspace
export PATH="$PWD/target/release:$PATH"
cd benchmarks/mldsa
tarn test
TARN_OPT_DIAG=1 TARN_BUILD_TRACE=1 tarn build -j 2 --opt-jobs 2
tarn audit --summary
tarn audit -j 2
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
