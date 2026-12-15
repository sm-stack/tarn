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
export LEAN_NUM_THREADS=2 CHECK_JOBS=1 CARGO_BUILD_JOBS=2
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

The release manifest intentionally has no test workload. To run `adder test`
on the three generated profile cases without changing layout selection,
use a separate project after the commands above. This tests the fast
layout. Read the release gas from Forge or `make profile`.

```sh
sample=$(mktemp -d ../../.context/tmp/broadcaster-test.XXXXXX)
cp -R src "$sample/"
sed 's|adder_path = "../.."|adder_path = "../../.."|' Adder.toml .adder/profile.toml > "$sample/Adder.toml"
(cd "$sample" && adder test)
```

[Release measurements and audit](../../docs/reports/compiler-opt-c12.md) ·
[Solidity baseline and proof format](../../docs/archive/broadcaster-b1.md)
