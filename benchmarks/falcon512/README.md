# Falcon-512 with Keccak-CTR

[Lean source](src/Main.lean) · [Manifest](Tarn.toml) · [All benchmarks](../README.md)

The ETHFALCON variant checks compressed signatures with a prepared NTT
key. KAT 16 costs **788,123 gas** in **4,363 bytes** (mean **789,716.70 gas**
across all 100 KATs). Against upstream `ZKNoxHQ/ETHFALCON` (`ZKNOX_ethfalcon.sol`
at `70ba38a0`, Solidity + hand-tuned inline Yul compiled with `solc 0.8.25`,
10,000 optimizer runs, measured on Osaka via `forge test --evm-version osaka`),
`ZKNOX_ethfalcon.verify` uses **1,335,452 gas** on KAT 16 (−40.98% for Tarn),
**1,337,449 gas** mean across all 100 KATs (total 133,744,932, −40.95% for Tarn),
and **7,136 bytes** runtime. Note that `ZKNOX_ethfalcon.verify` uses Solidity
ABI with pre-decompressed `s2` words, while Tarn takes selectorless packed
calldata and decompresses the signature on-chain. Its Keccak-CTR
hash-to-point operation is incompatible with standard SHAKE-256 signatures.
Callers must authenticate the key and bind the message to its domain.

The ordered entry `dispatch` lifts `verify` into a read-only transaction.
Five independent checks import `Witness.Data`. In [Statements](src/Statements.lean),
`tx_segments` joins them into `Verified.bytecode`, which proves `Runs` for every
call and initial state using only `[propext, Quot.sound]`. The audit rejected
both shortened and modified bytecode.

Runtime SHA-256 is `78620b415478a2694cdfbb54d206b6a2b80cc90c947f40ae5c1b5ae172ea771d`.

[Forge](test/Falcon512.t.sol) passed all three tests. KAT 16 returned 1,
a changed message returned 0 and a noncanonical key reverted. The
[Rust driver](vectors.rs) passed all 100 known-answer tests in revm
(78,971,670 execution gas in total, ranging from 787,162 to 792,643).
It also passed 5,000 differential cases, with 1,250 accepted and 3,750
rejected. Lean confirmed the four verdicts below and Anvil confirmed
the revm execution costs.

| Input | Result | Execution gas | Transaction gas |
| --- | ---: | ---: | ---: |
| KAT 0 | 1 | 788,286 | 836,598 |
| KAT 16 | 1 | 788,123 | 844,759 |
| Squared norm 34,034,726 | 1 | 788,510 | 835,318 |
| Squared norm 34,034,727 | 0 | 788,510 | 835,414 |

## Reproduce

From the repository root with Rust, elan and Foundry installed, run
the following commands.

```sh
export LEAN_NUM_THREADS=1 CHECK_JOBS=1 CARGO_BUILD_JOBS=2 RAYON_NUM_THREADS=2
make build
make lean
cd benchmarks/falcon512
make fetch
make check-release
```

`make fetch` uses curl to retrieve the [pinned inputs](upstream.sha256).
`make check-release` builds and proves the runtime, then runs Forge, the
Rust driver, Lean replay, Anvil measurements and the audit and tamper checks.
For the upstream SHAKE probe, run `make shake` with `SOLC` pointing to solc 0.8.34.
