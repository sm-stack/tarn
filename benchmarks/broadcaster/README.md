# Broadcaster storage proofs

[Lean source](src/Main.lean) · [Manifest](Adder.toml) · [All benchmarks](../README.md)

The verifier checks a block header and two Merkle Patricia trie proofs
against a trusted block hash. The caller must establish block finality.
The verified runtime occupies **3,664 bytes**. On [mainnet slot 2](mainnet.json)
the [Solidity wrapper](Reference.sol) used 3.87× as much execution gas.

| Input | Result | Adder execution gas | Solidity execution gas | Adder transaction gas |
| --- | ---: | ---: | ---: | ---: |
| Slot 2 | 18 | **205,970** | 796,502 | 346,026 |
| Slot 5 | 0 | **205,647** | 777,481 | 347,871 |

Verification passed for **60 proof modules**. The audit matched the runtime
to `Verified.code`, checked both tamper cases and passed fresh kernel replay
(`leanchecker --fresh AuditReplay`). The expanded `contract.entry` and the
proof use `[propext, Quot.sound]`.

[Forge](test/Broadcaster.t.sol) passed all three tests, including a wrong
header hash that reverted with `WrongHeader`. Its slot 2 execution log
matched revm. On all [45 vectors](../../tools/bench/src/broadcaster/),
Lean, Anvil and revm gave the expected Adder results. Solidity agreed on
40 of 45. Only Adder accepted an inline-only proof. Adder rejected four
inputs that Solidity accepted (bad padding, a trailing node, a leading
zero and a value trailer).

## Reproduce

From the repository root with Rust, elan and Foundry installed, run
the following commands.

```sh
export LEAN_NUM_THREADS=2 CHECK_JOBS=2 CARGO_BUILD_JOBS=2
(cd formal && lake build Adder)
cargo build --release --workspace
export PATH="$PWD/target/release:$PATH"
cd benchmarks/broadcaster
adder test
adder build -j 2
adder inspect
adder verify -j 2
adder audit -j 2
forge test -vv
```

For the 45-vector comparison, continue in the same directory. The fetch
step uses Git, curl and tar to retrieve the pinned upstream project and
its Solidity dependencies.

```sh
cargo run --release -p bench -- broadcaster-fetch
make CHECK_JOBS=2 reference
cargo run --release -p bench -- broadcaster-vectors
(cd .adder && lake env lean ../Replay.lean)
cargo run --release -p bench -- broadcaster-measure
```

`broadcaster-measure` starts a disposable Osaka chain unless `RPC` points
to a local Anvil instance. These optional commands run the separate
[Forge comparison](Compare.t.sol) and check rejection of modified runtime bytes.

```sh
(cd "${TMPDIR:-/tmp}/adder-bench/broadcaster-forge" && forge test --use 0.8.30)
cargo run --release -p bench -- check-integrity broadcaster
```

The [slot 2 call](fixtures/mainnet-slot-2.bin) supplies the profile for
`adder build`. Run `adder profile` after building to measure that call.
`broadcaster-vectors` checks its encoding against `mainnet.json` and generates
the shallow and embedded cases. `make profile` runs all three against the
same release runtime in a temporary project.
