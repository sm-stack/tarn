# Lighter BLS12-381 PLONK

[Lean source](src/Main.lean) · [Manifest](Adder.toml) · [All benchmarks](../README.md)

Each fixed-key build uses **354,699 gas** and **10,424 bytes** vs
357,074 gas and 8,073 bytes for Lighter. On batch 293213 precompiles
consume 337,604 gas (95.2%). Two fewer Modexp calls save 4,564 gas,
offset by 2,189 extra gas for EVM logic. Net savings are 2,375 gas.

Eight SHA-256 inputs share one buffer. On batch 293213, peak memory
fell from 380 to 305 words and expansion cost fell from 1,422 to 1,096
gas. Including expansion, EVM execution outside precompiles fell from
18,069 to 17,095 gas. Lighter uses 85 words and 14,906 gas outside
precompiles.

## Reproduce

From the repository root with Rust, elan and Foundry installed, run
the following commands. You also need Git, curl, network access and solc 0.8.25.

```sh
export LEAN_NUM_THREADS=2 CHECK_JOBS=2 CARGO_BUILD_JOBS=2
make build lean
export PATH="$PWD/target/release:$PATH"
cd benchmarks/zklighter
make reference
for project in . .adder/mainnet; do
  (cd "$project" && adder check && adder build -j 2 --opt-jobs 2 &&
    adder verify -j 2 && adder audit -j 2) || exit 1
done
forge test -vv --gas-report
cargo run --release -p bench -- zklighter-traces
```

Set `SOLC` to the absolute path of solc 0.8.25 if it is outside macOS SVM.
The [reference step](../../tools/bench/src/zklighter.rs) checks the two Solidity source hashes
and generates the mainnet project. The references target Cancun and run
on Osaka. The [Forge harness](test/ZkLighter.t.sol) uses solc 0.8.34.

Both mainnet proofs (batches 293213 and 293211) pass with the Ethereum
key and fail with the GitHub key in both implementations. No positive
fixture is available for the GitHub key. The [trace check](../../tools/bench/src/zklighter.rs)
compares SHA-256, G1 MSM and pairing inputs for both keys.
