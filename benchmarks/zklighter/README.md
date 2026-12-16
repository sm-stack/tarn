# Lighter BLS12-381 PLONK

[Lean source](src/Main.lean) · [Manifest](Adder.toml) · [All benchmarks](../README.md)

## Osaka results

Each fixed-key verifier uses **354,685 execution gas** per batch and
**10,419 runtime bytes**. The corresponding Solidity verifier uses 357,074
gas and 8,073 bytes. Adder saves 2,389 gas per call and adds 2,346 bytes.
Forge's `lastCallGas` excludes base and calldata gas.

| Mainnet batch | Ethereum key | GitHub key | Adder gas per key | Solidity gas per key |
|---|---|---|---:|---:|
| [293213](fixtures/batch-293213.bin) | `true` | `false` | 354,685 | 357,074 |
| [293211](fixtures/batch-293211.bin) | `true` | `false` | 354,685 | 357,074 |

Both implementations returned the same booleans on both proofs. No
positive fixture is available for the GitHub key. Both batches informed
layout selection for each key. The optimizer selected the cascade layout
from eight passing candidates per key. The manifest sets `inline = "never"`
to skip an optional frame placement that exceeded the 300-second Lean
kernel limit for both keys. Both runtimes are byte-identical to `021c476`.

The precompile helpers use `revertString!` for standard errors. The modular
exponentiation failure preserves the reference's unusual encoding, which
writes all 13 bytes of `error mod exp` but declares a length of 12.

Each key passed two Adder tests, inspection, verification of **58 proof
modules** and a fresh `leanchecker --fresh AuditReplay` check. Each audit
matched the runtime to `Verified.code`, reported only `[propext, Quot.sound]`
and passed both tamper checks. All 12 shared Forge tests passed.

| Key | Runtime SHA-256 |
|---|---|
| Ethereum | `244167dd625ba579c66e6bd62ea39fa2387b58e2ec882dc8061e6f90c60dc9aa` |
| GitHub | `ee5a4094e7996233bf8d9acec497e773ad873df2fe7438f83488548879fbd6df` |

## Reproduce

From the repository root with Rust, elan and Foundry installed, run
the following commands. You also need Git, curl, network access and solc 0.8.25.

```sh
export LEAN_NUM_THREADS=2 CHECK_JOBS=2 CARGO_BUILD_JOBS=2 RAYON_NUM_THREADS=2
cargo build --release --workspace
export PATH="$PWD/target/release:$PATH"
cd benchmarks/zklighter
make CHECK_JOBS=2 reference
for project in . .adder/mainnet; do
  (cd "$project" && adder test && adder build -j 2 --opt-jobs 2 && adder inspect &&
    adder verify -j 2 && adder audit -j 2) || exit 1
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
