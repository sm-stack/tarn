# Broadcaster storage proofs

[Lean source](src/Main.lean) · [Manifest](Tarn.toml) · [All benchmarks](../README.md)

The verifier checks a block header and two Merkle Patricia trie proofs
against a trusted block hash. The caller must establish block finality.
The ordered runtime occupies **3,519 bytes**, down from 3,638 bytes.
The compiler shares repeated RLP decoding and checks each use in the
ordered proof. The manifest needs no frame list.

| Input | Result | Previous execution gas | Ordered execution gas | Solidity execution gas |
| --- | ---: | ---: | ---: | ---: |
| Slot 2 | 18 | 191,850 | **189,714** | 796,502 |
| Slot 5 | 0 | 191,431 | **189,186** | 777,481 |

The [statement](src/Statements.lean) connects `dispatch` to the runtime in
`out/Witness.hex`. Strict audit of `Verified.bytecode` reports
`[propext, Quot.sound]`. The runtime SHA-256 is
`92152672858620caed8020d550c63a34105dd8dbf11fc4f4977127ef27e943e4`.

[Forge](test/Broadcaster.t.sol) checks both mainnet results and a wrong
header hash that must revert with `WrongHeader`. The optional
[45-vector comparison](../../tools/bench/src/broadcaster/) also checks
inline children, padding, trailing nodes, leading zeros and value trailers.

## Reproduce

From the repository root with Rust, elan and Foundry installed, run
the following commands.

```sh
export LEAN_NUM_THREADS=1 CHECK_JOBS=1 CARGO_BUILD_JOBS=2 RAYON_NUM_THREADS=2
(cd formal && lake build Tarn)
cargo build --release --workspace
export PATH="$PWD/target/release:$PATH"
cd benchmarks/broadcaster
tarn build
tarn audit --claim Statements.Verified.bytecode --strict-axioms
forge test -vv
```

For the 45-vector comparison, continue in the same directory. The fetch
step uses Git, curl and tar to retrieve the pinned upstream project and
its Solidity dependencies.

```sh
cargo run --release -p bench -- broadcaster-fetch
make reference
cargo run --release -p bench -- broadcaster-vectors
(cd src && lake env lean ../Replay.lean)
cargo run --release -p bench -- broadcaster-measure
```

`broadcaster-measure` starts a disposable Osaka chain unless `RPC` points
to a local Anvil instance. These optional commands run the separate
[Forge comparison](Compare.t.sol) and check rejection of modified runtime bytes.

```sh
(cd "${TMPDIR:-/tmp}/tarn-bench/broadcaster-forge" && forge test --use 0.8.30)
cargo run --release -p bench -- check-integrity broadcaster
```

After generating the vectors, `make profile` runs the [slot 2 call](fixtures/mainnet-slot-2.bin)
and the shallow and embedded cases against the same runtime with revm.
