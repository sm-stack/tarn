# Lighter BLS12-381 PLONK

[Lean source](src/Main.lean) · [Manifest](Adder.toml) · [All benchmarks](../README.md)

Each fixed-key build uses **355,673 gas** and **10,604 bytes** vs
357,074 gas and 8,073 bytes for Lighter. On batch 293213 precompiles
consume 337,604 gas (94.9%). Two fewer Modexp calls save 4,564 gas,
offset by 3,163 extra gas for EVM logic. Net savings are 1,401 gas.

## Reproduce

From the repository root with Rust, elan and Foundry installed, run
the following commands. You also need Git, curl, Node, network access and solc 0.8.25.

```sh
export LEAN_NUM_THREADS=2 CHECK_JOBS=1 CARGO_BUILD_JOBS=2
make build lean
export PATH="$PWD/target/release:$PATH"
cd benchmarks/zklighter
make reference
for project in . .adder/mainnet; do
  (cd "$project" && adder test && adder build -j 2 --opt-jobs 2 &&
    adder verify -j 2 && adder audit -j 2) || exit 1
done
forge test -vv --gas-report
node traces.mjs
```

Set `SOLC` to the absolute path of solc 0.8.25 if it is outside macOS SVM.
The [reference step](mainnet.mjs) checks the two Solidity source hashes
and generates the mainnet project. The references target Cancun and run
on Osaka. The [Forge harness](test/ZkLighter.t.sol) uses solc 0.8.34.

Both mainnet proofs (batches 293213 and 293211) pass with the Ethereum
key and fail with the GitHub key in both implementations. No positive
fixture is available for the GitHub key. The [trace check](traces.mjs)
compares SHA-256, G1 MSM and pairing inputs for both keys.

[Benchmark and audit hashes](../../docs/reports/zklighter-bls12381-plonk.md) ·
[Opcode breakdown](../../docs/reports/evmopt-xray-mldsa-zklighter.md#stage-c-12c-results)
