# ML-DSA-44 against Fireblocks

[Lean source](src/Main.lean) · [Manifest](Adder.toml) · [All benchmarks](../README.md)

The verified kernel occupies **19,398 bytes** in one contract. The seed
call costs **1,138,659 gas** vs Fireblocks at 1,222,945. Adder costs less
on all 100 known-answer calls, totaling 159,975,820 vs 172,581,722 gas.

## Reproduce

The [manifest](Adder.toml) inlines `commitment` to match the measured
kernel and avoid high memory use during export.

Run from the repository root with Rust, elan and Foundry installed.

```sh
export LEAN_NUM_THREADS=2 CHECK_JOBS=2 CARGO_BUILD_JOBS=2
make build lean
export PATH="$PWD/target/release:$PATH"
cd benchmarks/mldsa
adder check
adder build -j 2 --opt-jobs 2
adder verify -j 2
adder audit -j 2
forge test -vv --gas-report
```

Keep `--gas-report` for the reported account costs. The [Forge suite](test/MlDsa.t.sol)
uses [checked-in vectors](test/vectors/) and the [Fireblocks implementation](fireblocks/).
It covers pure mode with an empty context, including malformed signatures.
The optimizer profiles [KAT 11](fixtures/kat11.bin) and [KAT 43](fixtures/kat43.bin).
To regenerate the calls and test shards, check out [Fireblocks](https://github.com/fireblocks-labs/evm-ml-dsa-verifier/tree/cca262b537a5ac2ee55efb427e5c61de0308e566)
at `cca262b537a5ac2ee55efb427e5c61de0308e566` and run
`cargo run --release -p bench -- mldsa-fixtures /path/to/evm-ml-dsa-verifier`.
The [Rust generator](../../tools/bench/src/mldsa.rs) prepares public keys and
reproduces the deterministic seed and padding cases.

Gas includes the [483-byte Solidity adapter](AdderVerifier.sol). Only the
kernel has a compilation proof. Both implementations require an authenticated
20,545-byte prepared key contract. Measurements exclude registration, key
preparation and deployment.
