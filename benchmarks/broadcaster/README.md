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
forge test -vv --gas-report
make fetch reference vectors bench profile
```

[Forge](test/Broadcaster.t.sol) checks slots 2 and 5 and a changed header.
The last line needs Git, Node, npm and network access. It fetches the pinned
upstream project and runs the [45 vectors](vectors.cjs), Lean replay and
Anvil comparison. Five differences are expected. Adder accepts an inline-only
proof and rejects bad padding, a trailing node, a leading zero and a value
trailer. [Compare.t.sol](Compare.t.sol) serves the separate upstream harness.

The [slot 2 call](fixtures/mainnet-slot-2.bin) supplies the profile for
`adder build`. Run `adder profile` after building to measure that call.
`make vectors` checks its encoding against `mainnet.json` and generates
the shallow and embedded cases. `make profile` runs all three against the
same release runtime in a temporary project.
