# Broadcaster storage proofs

[Lean source](src/Main.lean) · [Manifest](Adder.toml) · [All benchmarks](../README.md)

The verifier checks a block header and two Merkle Patricia trie proofs
against a trusted block hash. On [mainnet slot 2](mainnet.json) it returns
18 and uses **209,839 gas** in **3,762 bytes**. The [Solidity wrapper](Reference.sol)
used 796,502 gas (3.80×). The caller must establish block finality.

## Reproduce

From the repository root with Rust, elan and Foundry installed, run
the following commands.

```sh
export LEAN_NUM_THREADS=2 CHECK_JOBS=2 CARGO_BUILD_JOBS=2
make build lean
export PATH="$PWD/target/release:$PATH"
cd benchmarks/broadcaster
adder build -j 2
adder verify -j 2
adder audit -j 2
cargo run --release -p bench -- check-integrity broadcaster
forge test -vv --gas-report
cargo run --release -p bench -- broadcaster-fetch
make reference
cargo run --release -p bench -- broadcaster-vectors
(cd .adder && lake env lean ../Replay.lean)
cargo run --release -p bench -- broadcaster-measure
(cd "${TMPDIR:-/tmp}/adder-bench/broadcaster-forge" && forge test --use 0.8.30)
make profile
```

[Forge](test/Broadcaster.t.sol) checks slots 2 and 5 and a changed header.
The fetch step uses Git, curl and tar to retrieve the pinned upstream project
and its Solidity dependencies. The [45 vectors](../../tools/bench/src/broadcaster/)
run in Lean, Anvil, revm and Forge. Five differences are expected. Adder accepts an inline-only
proof and rejects bad padding, a trailing node, a leading zero and a value
trailer. [Compare.t.sol](Compare.t.sol) serves the separate upstream harness.

The [slot 2 call](fixtures/mainnet-slot-2.bin) supplies the profile for
`adder build`. Run `adder profile` after building to measure that call.
`broadcaster-vectors` checks its encoding against `mainnet.json` and generates
the shallow and embedded cases. `make profile` runs all three against the
same release runtime in a temporary project.

`broadcaster-measure` starts a disposable Osaka chain unless `RPC` points
to a local Anvil instance.
