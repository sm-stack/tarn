# Lighter BLS12-381 PLONK

[Lean source](src/Main.lean) · [Manifest](Tarn.toml) · [All benchmarks](../README.md)

## Osaka results

Both ordered verifiers use **364,554 execution gas** per batch and
**22,518 runtime bytes**. The previous stateless build used 354,160 gas
and 10,281 bytes. Forge's `lastCallGas` excludes base and calldata gas.

| Mainnet batch | Ethereum key | GitHub key | Tarn gas per key | Solidity gas per key |
|---|---|---|---:|---:|
| [293213](fixtures/batch-293213.bin) | `true` | `false` | 364,554 | 357,074 |
| [293211](fixtures/batch-293211.bin) | `true` | `false` | 364,554 | 357,074 |

Both implementations returned the same booleans on both proofs. No
positive fixture is available for the GitHub key. Each key uses the same ordered
dispatch and custom calldata decoder, including support for unaligned,
aliased and unpadded tails. The checker validates each precompile call
with its exact input length and verifies all projections of its result
together.

The precompile helpers use `stringPayload` for standard errors. The modular
exponentiation failure preserves the reference's unusual encoding, which
writes all 13 bytes of `error mod exp` but declares a length of 12.

Each key has a kernel-checked `Verified.bytecode` claim with only
`[propext, Quot.sound]`. The Forge suite checks both keys against their
respective Solidity implementations.

| Key | Runtime SHA-256 |
|---|---|
| Ethereum | `c1ae849c78e360c5e6a8e0811470523d0a5adb2a5974c2879971b6cc99ce7135` |
| GitHub | `b01c27352f5e4985f35beda7c3b56f907bd227aa0da9d28b570784852b635253` |

## Reproduce

From the repository root with Rust, elan and Foundry installed, run
the following commands. You also need curl, network access and solc 0.8.25.

```sh
export LEAN_NUM_THREADS=1 CHECK_JOBS=1 CARGO_BUILD_JOBS=2 RAYON_NUM_THREADS=2
cargo build --release --workspace
export PATH="$PWD/target/release:$PATH"
cd benchmarks/zklighter
make check
```

Set `SOLC` to the absolute path of solc 0.8.25 if it is outside macOS SVM.
The [reference step](../../tools/bench/src/zklighter.rs) checks the GitHub and Sourcify source hashes
and generates the mainnet project. The references target Cancun and run
on Osaka. The [Forge harness](test/ZkLighter.t.sol) uses solc 0.8.34.

The Lean test oracle cannot supply precompile results. The tracked manifest
therefore specifies the GitHub key's expected return word for each batch.
`make reference` sets the return words to one in the generated Ethereum-key
manifest. For a separate comparison of SHA-256, G1 MSM and pairing inputs
for both keys, run `cargo run --release -p bench -- zklighter-traces`.
