# Lighter BLS12-381 PLONK

[Lean source](src/Main.lean) · [Manifest](Tarn.toml) · [All benchmarks](../README.md)

## Osaka results

Each fixed-key verifier uses **354,160 execution gas** per batch and
**10,281 runtime bytes**. The corresponding Solidity verifier uses 357,074
gas and 8,073 bytes. Tarn saves 2,914 gas per call and adds 2,208 bytes.
Forge's `lastCallGas` excludes base and calldata gas.

| Mainnet batch | Ethereum key | GitHub key | Tarn gas per key | Solidity gas per key |
|---|---|---|---:|---:|
| [293213](fixtures/batch-293213.bin) | `true` | `false` | 354,160 | 357,074 |
| [293211](fixtures/batch-293211.bin) | `true` | `false` | 354,160 | 357,074 |

Both implementations returned the same booleans on both proofs. No
positive fixture is available for the GitHub key. Both batches informed
layout selection for each key. The optimizer selected the cascade layout
from eight passing candidates per key.

The precompile helpers use `stringPayload` for standard errors. The modular
exponentiation failure preserves the reference's unusual encoding, which
writes all 13 bytes of `error mod exp` but declares a length of 12.

Each key passed two Tarn tests, inspection, verification of **55 proof
modules** and a fresh `leanchecker --fresh AuditReplay` check. Each audit
matched the runtime to `Verified.code`, reported only `[propext, Quot.sound]`
and passed both tamper checks. All 12 shared Forge tests passed.

The Ethereum key was built and audited with a setting that kept the optimizer
from expanding frames, and has not been built or verified since: the block
explorer answers the download of its source with 403. The GitHub key kept its
bytes without the setting. The two sources differ only in constants, so the same is
expected of the Ethereum key and not measured.

| Key | Runtime SHA-256 |
|---|---|
| Ethereum | `4a8056fa5d253eb78990f91290aa7bd32c0c4958f2f465840fecf29632992d2d` |
| GitHub | `c00a634b38445c4a175034123042348ab0d3fddda3d54f2a2a607aba4595bc7a` |

## Reproduce

From the repository root with Rust, elan and Foundry installed, run
the following commands. You also need Git, curl, network access and solc 0.8.25.

```sh
export LEAN_NUM_THREADS=2 CHECK_JOBS=2 CARGO_BUILD_JOBS=2 RAYON_NUM_THREADS=2
cargo build --release --workspace
export PATH="$PWD/target/release:$PATH"
cd benchmarks/zklighter
make CHECK_JOBS=2 reference
for project in . .tarn/mainnet; do
  (cd "$project" && tarn test && tarn build --strict-trials -j 2 --opt-jobs 2 &&
    tarn audit --summary && tarn audit -j 2) || exit 1
done
forge test -vv
```

Set `SOLC` to the absolute path of solc 0.8.25 if it is outside macOS SVM.
The [reference step](../../tools/bench/src/zklighter.rs) checks the two Solidity source hashes
and generates the mainnet project. The references target Cancun and run
on Osaka. The [Forge harness](test/ZkLighter.t.sol) uses solc 0.8.34.

The Lean test oracle cannot supply precompile results. The tracked manifest
therefore specifies the GitHub key's expected return word for each batch.
`make reference` sets the return words to one in the generated Ethereum-key
manifest. For a separate comparison of SHA-256, G1 MSM and pairing inputs
for both keys, run `cargo run --release -p bench -- zklighter-traces`.
