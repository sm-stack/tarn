# Eight verified Osaka benchmarks

These H4 + Optimizer v2 results cover the runtimes audited at `0f37bff`.
Every fresh kernel audit passed (`leanchecker --fresh`), including both
Lighter keys. The last column shows passing Forge tests. Execution gas
excludes transaction base and calldata charges. Sizes exclude creation code.

| Verifier and fixture | Execution gas | Verified runtime | Comparison | Proof modules | Forge |
| --- | ---: | ---: | --- | ---: | ---: |
| [Broadcaster](broadcaster/README.md) · mainnet slot 2 | 205,970 | 3,664 B | Solidity used 796,502 gas (3.87× as much, a 74.1% saving for Adder). Slot 5 used 205,647 gas in Adder. | 60 | 3/3 |
| [Falcon-512](falcon512/README.md) · ETHFALCON KAT 16 | 830,567 | 4,677 B | The 100 known-answer tests (KATs) averaged 832,155.15 gas. | 10 | 3/3 |
| [leanSPHINCS-144](lean-sphincs-144/README.md) · `key0_0` | 70,671 | 21,704 B | 13.6% below official Solidity (81,822) and 10 gas below hand-tuned ZeroDev (70,681). The `kat` fixture used 70,658 gas. | 220 | 4/4 |
| [leanSPHINCS-160](lean-sphincs-160/README.md) · `key0_0` | 79,193 | 24,558 B | Ten valid calls averaged 79,203.9 gas vs 90,019.8 for Solidity (−12.0%). Only 18 B remain under EIP-170. | 190 | 12/12 |
| [ML-DSA-44](mldsa/README.md) · `seed` | 1,180,713 kernel / 1,187,227 adapted | 19,510 B kernel | Cheaper on 100/100 KATs, totaling 165,284,884 gas vs 172,581,722 for Fireblocks (−4.23%). | 39 | 15/15 |
| [Lighter BLS12-381 PLONK](zklighter/README.md) · batches 293213 and 293211 | 354,685 | 10,419 B | Solidity used 357,074 gas (−0.67% for Adder) and 8,073 B. | 58 per key | 12/12 |
| [Ziren STARK](ziren/README.md) · `CompactShrink` | **9,839,824** raw / 10,142,955 Mode 3 | 48,392 B across 3 contracts | OPSuccinct used 10,580,055 raw (−7.00% for Adder) and 10,790,610 in Mode 3 (−6.00%). | 273 | 5/5 |
| [Airbender v3](airbender/README.md) · `ethproofs_soundcalc` | **3,340,166** raw / 3,502,427 wrapped | 43,457 B across 2 contracts | ZKsync’s 2,794-line Yul verifier used 3,656,477 gas. Adder saved 8.65% raw and 4.21% wrapped. | 121 | 54/54 |

## How to read the results

Each project uses its own call format and meter. The optimizer can use the
measured inputs to select a layout. Compilation proofs establish runtime
agreement with Lean source. Gas, deployment and protocol correctness
require separate evidence.

- **Broadcaster** checks a supplied block hash. The 45 vectors ran on Lean,
  Anvil and revm. Five expected differences from Solidity cover one inline
  proof and four malformed encodings.
- **Falcon-512** uses a prepared key and ETHFALCON’s Keccak-CTR variant.
  Coverage includes 5,000 differential cases. All 512 noncanonical keys reverted.
- **leanSPHINCS-144** uses the unmodified natural source. The ZeroDev
  comparison applies to the valid `key0_0` call. Malformed inputs can
  change the ranking.
- **leanSPHINCS-160** covers 37 vectors and 552,000 single-bit mutations.
  SHA-256 digests of the Correctness and Security files match upstream
  `ethereum/lean-sphincs/formal`. The [soundness bridge](lean-sphincs-160/bridge/Bridge.lean)
  proves that for every call (`∀ cd`) with matching oracles, returning one
  implies valid ABI input and upstream acceptance. Exact boolean equivalence
  requires canonical calls.
- **ML-DSA-44** includes a separate 483 B Solidity adapter in the adapted
  seed and KAT comparisons. The adapter lies outside the theorem. Both
  implementations use prepared keys and exclude key preparation and deployment.
- **Lighter** spends 95.2% of execution gas on precompiles for batch 293213.
  Both proofs pass with the Ethereum mainnet key and fail with the GitHub
  key, matching the corresponding Solidity builds.
- **Ziren** uses one 206 KB proof. Mode 3 adds a Solidity wrapper outside
  the raw theorem. OPSuccinct spans 48–49 contracts (658,679 B). Raw
  deployment costs 10.57M gas for Adder vs 144.55M for OPSuccinct.
- **Airbender** uses one 109,268 B registry proof. The wrapped call includes
  the 590 B `IVerificationRegistry` adapter and registry call. Both sit
  outside the raw theorem.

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
