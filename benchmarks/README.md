# Verified Osaka benchmarks

Each row measures a particular input to a stateless verifier. Lean checked
the selected runtime against its source, and each reported audit replayed
the import closure with `leanchecker --fresh`. The proofs establish compiler
correctness for those bytes. They leave protocol correctness, gas costs,
deployment and the external adapters below to separate review.

| Project and fixture | Execution gas | Verified runtime | Comparison and coverage |
| --- | ---: | ---: | --- |
| [Broadcaster](broadcaster/README.md) · mainnet slot 2 | 209,839 | 3,762 B | Solidity used 796,502 gas (3.80×). Five expected differences in 45 vectors. |
| [Falcon-512](falcon512/README.md) · KAT 16 | 831,082 | 4,678 B | 100 known-answer tests (KATs) and 5,000 differential cases. ETHFALCON Keccak-CTR variant. |
| [leanSPHINCS](lean-sphincs/README.md) · key0_0 | 71,160 | 22,675 B | 13.0% below official Solidity at 81,822. Matched 696/696 outcomes. |
| [ML-DSA-44](mldsa/README.md) · seed | 1,140,923 | 19,400 B | 160,231,596 gas over 100 KATs vs Fireblocks at 172,581,722. Lower on 100/100 calls. |
| [Lighter BLS12-381 PLONK](zklighter/README.md) · either batch and key | 355,673 | 10,604 B | Lighter used 357,074 gas and 8,073 B. GitHub and Ethereum mainnet keys tested separately. |
| [Ziren STARK](ziren/README.md) · raw CompactShrink | 9,994,005 | 46,872 B across 3 contracts | 10,248,344 deploy gas vs OPSuccinct at 144,547,894 across 49 contracts. Raw execution costs 5.54% less. |

Execution excludes transaction base and calldata charges. Runtime sizes
exclude creation code. Each benchmark uses its own call format and meter.
The optimizer can select a layout using the same inputs later measured.

## How to read the results

- **Broadcaster** checks a supplied block hash. The [Solidity measurement](../docs/archive/broadcaster-b1.md#osaka-measurements)
  and [release result](../docs/reports/compiler-opt-c12.md#release-measurements)
  use the same slot. The implementations disagree on one inline proof and
  four malformed encodings.
- **Falcon-512** uses a prepared key. The [100 valid calls](../docs/reports/compiler-opt-c12.md#source-vectors-and-foundry)
  averaged 832,670.15 gas. The single KAT is neither a mean nor a comparison
  with standard SHAKE-256 Falcon.
- **leanSPHINCS** saves gas on a valid signature but spends 479 more than
  [ZeroDev](../docs/reports/lean-sphincs.md) on that call. The [mixed corpus](../docs/reports/compiler-opt-c12.md#source-vectors-and-foundry)
  reverses the result against official Solidity, averaging 72,577 vs 59,409.
- **ML-DSA-44** fits in one kernel. Gas includes a separate 483-byte
  Solidity adapter outside the proof. Both implementations use a prepared
  key contract. [The comparison](../docs/reports/mldsa-fireblocks.md#measurements)
  excludes key preparation and deployment.
- **Lighter** spends 337,604 gas (94.9%) inside precompiles on batch 293213.
  That leaves about 5% for EVM optimization at a fixed precompile workload.
  [Two fewer Modexp calls](../docs/reports/evmopt-xray-mldsa-zklighter.md#stage-c-12c-results)
  save 4,564 gas, while EVM logic costs 3,163 more. Net savings are 1,401
  gas (0.39%). Only the mainnet key accepts the two real proofs.
- **Ziren** saves 134,299,550 gas on raw deployment. The same proof uses
  9,994,005 gas raw and 10,297,136 in Mode 3, compared with 10,580,055
  and 10,790,610 for OPSuccinct. The [Mode 3 comparison](../docs/reports/ziren-wave5b.md#osaka-comparison)
  includes the separate Solidity decoder outside the raw proof. The
  [runtime hashes and pins](../docs/reports/ziren-wave5b.md#deployed-code)
  cover Main and its two satellites.

## Reproduction

Each project links its source, fixture requirements and commands. Start in a
checkout with Rust, Cargo, [elan](https://github.com/leanprover/elan) and
[Foundry](https://getfoundry.sh/). The reports used Lean 4.33.0 and Foundry
1.7.1. Check the SHA-256 of the decoded runtime against the linked report
before attributing its numbers to a new build.

The [SWAR microbenchmarks](swar/README.md) compare scalar and packed
operations separately from these six applications.
