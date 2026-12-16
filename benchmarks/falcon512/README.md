# Falcon-512 with Keccak-CTR

[Lean source](src/Main.lean) · [Manifest](Adder.toml) · [All benchmarks](../README.md)

The ETHFALCON variant checks compressed signatures with a prepared NTT
key. KAT 16 costs **830,567 gas** in **4,677 bytes**. Its Keccak-CTR
hash-to-point operation is incompatible with standard SHAKE-256 signatures.
Callers must authenticate the key and bind the message to its domain.

Verification passed for **10 proof modules**. The audit matched the
runtime to `Verified.code`, passed both tamper checks and replayed the
full proof with `leanchecker --fresh AuditReplay`. The expanded `verify`
entry and the proof use `[propext, Quot.sound]`.

[Forge](test/Falcon512.t.sol) passed all three tests. KAT 16 returned 1,
a changed message returned 0 and a noncanonical key reverted. The
[Rust driver](vectors.rs) passed all 100 known-answer tests in revm
(83,215,515 execution gas in total, ranging from 829,745 to 835,043).
It also passed 5,000 differential cases, with 1,250 accepted and 3,750
rejected. Lean confirmed the four verdicts below and Anvil confirmed
the revm execution costs.

| Input | Result | Execution gas | Transaction gas |
| --- | ---: | ---: | ---: |
| KAT 0 | 1 | 830,772 | 879,084 |
| KAT 16 | 1 | 830,567 | 887,203 |
| Squared norm 34,034,726 | 1 | 831,453 | 878,261 |
| Squared norm 34,034,727 | 0 | 831,442 | 878,346 |

## Reproduce

From the repository root with Rust, elan and Foundry installed, run
the following commands.

```sh
export LEAN_NUM_THREADS=2 CHECK_JOBS=2 CARGO_BUILD_JOBS=2
(cd formal && lake build Adder)
cargo build --release --workspace
export PATH="$PWD/target/release:$PATH"
cd benchmarks/falcon512
adder test
adder build -j 2
adder inspect
adder verify -j 2
adder audit -j 2
forge test -vv
make CHECK_JOBS=2 fetch
make CHECK_JOBS=2 vectors
```

`make fetch` uses curl to retrieve the [pinned inputs](upstream.sha256).
`make vectors` runs the Rust driver, Lean replay and Anvil measurements.
Afterward, `make tamper` optionally checks rejection of shortened and
modified runtimes. For the upstream SHAKE probe, run
`make shake` with `SOLC` pointing to solc 0.8.34.
