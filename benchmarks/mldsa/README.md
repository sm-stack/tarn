# ML-DSA-44 against Fireblocks

[Lean source](src/Main.lean) · [Manifest](Adder.toml) · [All benchmarks](../README.md)

The verified kernel occupies **19,123 bytes** in one contract. The seed
call costs **1,136,588 gas** through the [483-byte adapter](AdderVerifier.sol).
Adder used less gas on all 100 known-answer calls, saving 11,211,372 gas
in total (6.50%).

| Forge execution gas | Adder including adapter | Fireblocks |
| --- | ---: | ---: |
| Seed | 1,136,588 | 1,217,945 |
| KATs 0–24 | 31,457,109 | 33,696,923 |
| KATs 25–49 | 37,385,060 | 39,997,393 |
| KATs 50–74 | 43,305,704 | 46,294,257 |
| KATs 75–99 | 49,222,477 | 52,593,149 |
| **100 known-answer calls** | **161,370,350** | **172,581,722** |

The raw kernel used 1,130,074 gas on the seed in Forge. The optimizer
measured 1,247,827 gas on [KAT 11](fixtures/kat11.bin) and 1,558,423 on
[KAT 43](fixtures/kat43.bin) in revm, also without the adapter.

Verification passed for **39 proof modules**. The audit matched the kernel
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
(cd formal && lake build Adder)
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
