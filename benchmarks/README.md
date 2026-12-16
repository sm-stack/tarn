# Verified Osaka benchmarks

Each row records a past measurement for one input to a stateless verifier.
Lean checked the selected runtime against its source. Each audit replayed
the import closure with `leanchecker --fresh`. The proofs establish compiler
correctness for those bytes. They leave protocol correctness, gas costs,
deployment and the external adapters below to separate review.

| Project and fixture | Execution gas | Verified runtime | Comparison and coverage |
| --- | ---: | ---: | --- |
| [Broadcaster](broadcaster/README.md) · mainnet slot 2 | 209,839 | 3,762 B | Solidity used 796,502 gas (3.80×). Five expected differences in 45 vectors. |
| [Falcon-512](falcon512/README.md) · KAT 16 | 831,082 | 4,678 B | 100 known-answer tests (KATs) and 5,000 differential cases. ETHFALCON Keccak-CTR variant. |
| [leanSPHINCS-144](lean-sphincs-144/README.md) · key0_0 | 71,160 | 22,675 B | 13.0% below official Solidity at 81,822. Matched 696/696 outcomes. |
| [leanSPHINCS-160](lean-sphincs-160/README.md) · key0_0 | 79,193 | 24,558 B | Upstream Solidity used 89,958 gas. Tested 37 calls and 552,000 single-bit mutations. |
| [ML-DSA-44](mldsa/README.md) · seed | 1,138,659 | 19,398 B | 159,975,820 gas over 100 KATs vs Fireblocks at 172,581,722. Lower on 100/100 calls. |
| [Lighter BLS12-381 PLONK](zklighter/README.md) · either batch and key | 354,699 | 10,424 B | Lighter used 357,074 gas and 8,073 B. GitHub and Ethereum mainnet keys tested separately. |
| [Ziren STARK](ziren/README.md) · raw CompactShrink | 9,994,005 | 46,872 B across 3 contracts | 10,248,344 deploy gas vs OPSuccinct at 144,547,894 across 49 contracts. Raw execution costs 5.54% less. |
| [Airbender](airbender/README.md) · raw registry proof | 3,339,460 | 43,449 B across 2 contracts | With the reporting adapter, 3,501,721 gas vs 3,656,477 for the published verifier. |

Execution excludes transaction base and calldata charges. Runtime sizes
exclude creation code. Each benchmark uses its own call format and meter.
The optimizer can select a layout using the same inputs later measured.

## How to read the results

- **Broadcaster** checks a supplied block hash. Both implementations use
  the same slot. They disagree on one inline proof and four malformed
  encodings.
- **Falcon-512** uses a prepared key. The 100 valid calls averaged
  832,670.15 gas. KAT 16 measures a single Keccak-CTR signature.
- **leanSPHINCS-144** saves gas on a valid signature but spends 479 more than
  ZeroDev on that call. Across the mixed corpus, Adder averaged 72,577 gas
  and official Solidity averaged 59,409.
- **leanSPHINCS-160** uses 20-byte nodes. Its c-14e runtime has 18 bytes
  of EIP-170 headroom. The valid signatures averaged 79,203.9 gas.
- **ML-DSA-44** fits in one kernel. Gas includes a separate 483-byte
  Solidity adapter outside the proof. Both implementations use a prepared
  key contract. The comparison excludes key preparation and deployment.
- **Lighter** spends 337,604 gas (95.2%) inside precompiles on batch 293213.
  That leaves about 5% for EVM optimization at a fixed precompile workload.
  Two fewer Modexp calls save 4,564 gas, while EVM logic costs 2,189 more.
  Net savings are 2,375 gas (0.67%). Only the mainnet key accepts the two
  real proofs.
- **Ziren** saves 134,299,550 gas on raw deployment. The same proof uses
  9,994,005 gas raw and 10,297,136 in Mode 3, compared with 10,580,055
  and 10,790,610 for OPSuccinct. The Mode 3 comparison
  includes the separate Solidity decoder outside the raw proof. The
  [Osaka results](ziren/osaka.json) include runtime hashes for Main,
  both satellites and the wrapper.
- **Airbender** takes an unpadded 109,268-byte proof. The c-14d raw
  measurement excludes the reporting adapter and registry call.

## Reproduction

Install Rust, [elan](https://github.com/leanprover/elan) and
[Foundry](https://getfoundry.sh/). From the repository root, build the
pinned Lean 4.36.0 library and the release tools.

```sh
export LEAN_NUM_THREADS=2 CHECK_JOBS=2 CARGO_BUILD_JOBS=2
(cd formal && lake build)
cargo build --release --workspace
export PATH="$PWD/target/release:$PATH"
```

Each tracked manifest describes one application. To load its fixtures
and check its Lean entry without generating bytecode, use `adder check`.
Large entries can take several minutes to elaborate.

```sh
git ls-files 'benchmarks/*/Adder.toml' | while read -r manifest; do
  (cd "$(dirname "$manifest")" && adder check) || exit 1
done
```

For one project, follow its linked README for any reference contracts,
compiler versions and setup. For example, to measure the Falcon workload
after the common setup, run

```sh
cd benchmarks/falcon512
adder build -j 2 --opt-jobs 2
adder profile
forge test -vv --gas-report
```

Each `[[bench]]` points to a complete binary call via `calldata_file`.
`adder build` uses these inputs for profile-guided layout selection and
`adder profile` measures the selected runtime. Foundry runs the functional
and mutation tests in `test/`. Compare runtime hashes before using the
recorded figures for a new build. The compiler and profiling inputs can
both change the selected layout.

For scalar and packed arithmetic in isolation, see the
[SWAR examples](../examples/swar/README.md).
