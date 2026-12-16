# Airbender v3 on Adder

[Lean entry](src/Main.lean) · [Build configuration](Adder.toml) · [Differential tests](test/Airbender.t.sol)

This benchmark verifies the ZKsync Airbender `ethproofs_soundcalc` L1 wrap
for final PC 278032. It takes the raw compressed proof as fallback calldata,
without a selector, ABI offset or length. The two returned words match the
[upstream interface](adapter/IVerificationRegistry.sol) in wire order.

| Word | Register bytes | Canonical value |
|---|---|---|
| `publicInput` | x10–x17 | `9000000000000000000000000000000000000000000000000000000000000000` |
| `auxInput` | x18–x25 | `612e1b71d97566bba4acdf70c0f59894960cc92b1c96d0e370d241f91928524b` |

The second word is the recursion chain hash. A production registry must check
it and authorize the reporting adapter. The test registry accepts every mark.

## Osaka results

Adder uses **3,340,166 gas raw** and **3,502,427 gas wrapped**
on a single [109,268-byte proof](fixtures/proof.bin). The optimizer used
this same proof for layout selection. The wrapped path makes the first
registry mark and saves 154,050 execution gas (4.21%) against the published
verifier. Wrapped deployment costs 1,525,505 gas more. The raw call omits
reporting and saves 316,311 gas (8.65%) against the published path.

The [adapter](adapter/AirbenderAdapter.sol) adds **590 runtime bytes** with
the current [pins](adapter/Pins.sol), as measured in both the solc 0.8.36
artifact and the deployed code. The 589-byte adapter belongs to the build
with stack and memory optimizations. The Lean theorem covers the raw
verifier under the satellite pin assumption. The adapter and registry are
outside that theorem.

| Path | Execution gas | Receipt gas | Deploy gas | Runtime bytes | Contracts |
|---|---:|---:|---:|---:|---:|
| Published verifier + setup | 3,656,477 | 5,416,633 | 8,115,905 | 37,055 | 2 |
| Raw, baseline | 3,463,572 | 5,223,728 | 9,603,923 | 44,172 | 2 |
| Raw, stack and memory optimizations | 3,474,808 | 5,234,964 | 9,688,188 | 44,575 | 2 |
| Raw, loop and decoder optimizations | 3,339,460 | 5,099,616 | 9,450,328 | 43,449 | 2 |
| **Raw, current** | **3,340,166** | **5,100,322** | **9,452,008** | **43,457** | **2** |
| Wrapped, baseline | 3,625,833 | 5,385,989 | 9,793,349 | 44,762 | 3 |
| Wrapped, stack and memory optimizations | 3,637,069 | 5,397,225 | 9,877,382 | 45,164 | 3 |
| Wrapped, loop and decoder optimizations | 3,501,721 | 5,261,877 | 9,639,790 | 44,039 | 3 |
| **Wrapped, current** | **3,502,427** | **5,262,583** | **9,641,410** | **44,047** | **3** |

The baseline rows replay a saved bundle built from the same Lean sources
for the same fixture. Both paths cost 706 more gas per call and use eight
more runtime bytes in the current build than in the preceding build. The
adapter and first registry mark add 162,261 execution gas.

The registry is identical on both reporting paths. Each makes its first
mark in a fresh instance, including five storage writes and one event.
The registry and the preinstalled deterministic deployer are excluded
from size, deployment and contract counts. The published pair and the
adapter use creation transactions. Adder uses the CREATE2 proxy at
`0x4e59b44847b379578588920cA78FbF26c0B4956C` with salt zero.

| Current deployment | Runtime bytes | Deploy gas |
|---|---:|---:|
| GkrWhirVerifier | 20,389 | 4,466,877 |
| Setup | 16,666 | 3,649,028 |
| Adder Main | 21,009 | 4,587,243 |
| Adder satellite | 22,448 | 4,864,765 |
| AirbenderAdapter | 590 | 189,402 |

[The Rust measurement](../../tools/bench/src/airbender.rs) subtracts 1,760,156 base and calldata gas from
each Anvil receipt and checks the result against the Osaka revm profile.
In Foundry 1.7.1 the three named logs match execution gas with
`forge test -vv` and receipt gas with `--gas-report`. Whole-test totals
include harness work. Upstream's 5,418,107 receipt
predates its chain checks and metadata removal, as explained in its
[measurement notes](https://github.com/matter-labs/zksync-airbender/blob/cd299028a91b37fbe9f875de0986bae94c0990a1/verifier_evm/generated_contracts/README.md#local-receipt-measurements).

### Gas by opcode

These are dynamic gas charges from `evmrun prof` for the successful raw
call, including the satellite. Stack shuffling counts `DUP*`, `SWAP*`
and `POP`. The `JUMP` row excludes conditional jumps and destinations.

| Operation | Baseline | Stack and memory optimizations | Loop and decoder optimizations | Current |
|---|---:|---:|---:|---:|
| Stack shuffling | 1,167,426 | 1,174,384 | 1,108,864 | 1,109,966 |
| Pushes | 600,653 | 603,752 | 593,070 | 592,872 |
| `MUL` | 264,955 | 264,955 | 211,245 | 211,245 |
| `MLOAD` | 80,457 | 81,039 | 80,556 | 80,457 |
| `MSTORE` | 51,691 | 52,277 | 51,790 | 51,691 |
| `JUMP` | 95,616 | 95,616 | 71,664 | 71,664 |

The compiler keeps a shift when reusing a scaled offset would extend its
lifetime alongside a live index. It converts 8,818 power-of-two products
to shifts, eliminates 1,423 bounds masks and advances a pointer by 100
bytes in 501 loop turns. Together these cut `MUL` from 52,991 to 42,249.
Inlining the three-result pair decoder at four hot callers helps cut
`JUMP` from 11,952 to 8,958. The rows show selected operations. The net
saving includes replacement instructions and memory expansion.

## Verifier

[Params](src/Params.lean) decodes pairs of 123-bit field elements in
big-endian order. Each element must be below `7 · 2^120 + 1`. The last
byte of each run must have zero padding. [Transcript](src/Transcript.lean)
reconstructs the little-endian register and timestamp image, checks x26–x29
and checks the memory permutation and rational lookup sums.

[Gkr](src/Gkr.lean) reconstructs the cubic transcript from factored
sumchecks in 20 dimension reductions and five circuit layers.
[Circuit](src/Circuit.lean) evaluates the gates, including the ten buckets
of signed linear and quadratic terms. [Fold](src/Fold.lean) batches the
openings and tracks the evaluation weights through 19 folds.
[Whir](src/Whir.lean) draws and authenticates 21, 19, 15, 12 and 11 queries
using Keccak-256 truncated to its first 25 bytes for tree nodes. The initial
round checks both memory and setup paths. The final round evaluates 64
monomial coefficients. Acceptance requires the final claim and exact
consumption of 109,268 bytes.

The [setup generator](../../tools/bench/src/airbender.rs) checks the SHA-256 of the pinned manifest.
It extracts the 512 level-9 nodes, 16 cap words and 3,353 bytes of gate
records from the setup runtime. [Setup](src/Setup.lean) stores
each 25-byte frontier entry in one word. The term table includes zero
extension for the last cross-word load. The automatic split puts the
frontier and base gate evaluation in the satellite and the cap in Main.
The Rust helper compares all three deployed regions byte for byte
with the published data contract, including unopened frontier nodes.

The final PC and these arrays are constants of the Lean program.
The adapter checks the code hash
of each module at deployment and on every call, then passes the returned
words to the registry. The adapter and registry are outside the Lean theorem.

The generated `Verified.bytecode` theorem relates Main to the Lean program
for every modeled call given the exact satellite runtime at its pinned
address. This covers the ROM reads. The model takes hashes from the chain
and abstracts gas and memory limits. Protocol soundness and equivalence to
the upstream Yul are separate questions.

The [54 Forge tests](test/Airbender.t.sol) compare all three paths
with the upstream mark and check callback data, sender and registry refusal.
The published, raw and wrapped verifiers must return empty reverts for
mutations of registers, timestamps, padding, field elements, sumchecks,
nonces, paths, coefficients and input lengths. Other tests corrupt the PC,
frontier, cap and gate table in deployed code and exercise adapter pins
at construction and on calls.

## Verification results

All 121 proof modules passed verification and fresh kernel replay.
The automatic split has no explicit proof weight cap. Main has weight
12,030 and the satellite has weight 1,648. The full manifest includes
113 Main modules and eight satellite modules.

`adder audit -j 2` checked the compiled type of `Verified.bytecode`,
matched the 21,009-byte Main runtime and the 22,448-byte satellite pin,
and ran `leanchecker --fresh AuditReplay`. Both tamper checks passed.
The only axioms are `[propext, Quot.sound]`. All 54 Forge tests passed.
Main's runtime SHA-256 is
`8e3a86c7bf71a102baf381c88baffdbbe0561c8c79f2d298cfa8e392edcd19f0`.

| Check | Wall time (s) | Peak RSS (bytes) | Peak RSS (GiB) | Swaps |
|---|---:|---:|---:|---:|
| `adder test` | 50.89 | 2,511,110,144 | 2.339 | 0 |
| `adder build -j 2 --opt-jobs 2` | 272.23 | 2,510,553,088 | 2.338 | 0 |
| `adder inspect` | 1.41 | 1,410,711,552 | 1.314 | 0 |
| `adder verify -j 2` | 257.06 | 2,447,605,760 | 2.280 | 0 |
| `adder audit -j 2` | 226.32 | 3,040,051,200 | 2.831 | 0 |
| `forge test -vv` | 1.17 | 70,893,568 | 0.066 | 0 |
| Anvil measurement | 0.95 | 32,555,008 | 0.030 | 0 |

These are single runs on an Apple M4 Pro with 24 GiB RAM, Lean v4.36.0
and the prebuilt compiler and library. The macOS `/usr/bin/time -l`
maximum RSS is a per-process high-water mark. Concurrent workers can
use more in total. Verification used the incremental Lake build. Audit
reused generated files and replayed the entire import closure from scratch.

## Provenance

The reference is [matter-labs/zksync-airbender at cd299028](https://github.com/matter-labs/zksync-airbender/tree/cd299028a91b37fbe9f875de0986bae94c0990a1/verifier_evm)
on `av_gkr_compiler`. Under `verifier_evm/` the JSON files come from
`generated_contracts/ethproofs_soundcalc/merged/`. The binary fixtures
decode `single_tx_calldata.hex` and `verified_mark.hex` from
`debug_data/ethproofs_soundcalc/`, the inputs of the upstream merged tests.
See [the upstream license](fixtures/LICENSE-MIT).

## Reproduction

Use Lean v4.36.0, Rust, Foundry 1.7.1 and solc 0.8.36 for
the adapter and registry. The comparison deploys published creation bytes
(solc 0.8.38, via IR, one optimizer run, Osaka). Start at the Adder root.

```sh
export LEAN_NUM_THREADS=2 CHECK_JOBS=2 CARGO_BUILD_JOBS=2
cargo build --release -p adder -p evmrun -p bench
export PATH="$PWD/target/release:$PATH"
cd benchmarks/airbender
adder test
adder build -j 2 --opt-jobs 2
adder inspect
adder verify -j 2
adder audit -j 2
cargo run --release -p bench -- airbender-pins
git diff --exit-code -- adapter/Pins.sol
RAYON_NUM_THREADS=2 forge test -vv
cargo run --release -p bench -- airbender-measure
```

The Rust helper saves the three `evmrun prof` reports in
`.adder/measure/{published,raw,wrapped}.txt`. To repeat the raw profile
for this two-contract bundle, run

```sh
sat=$(sed -n 's/.*SAT_0 = address(bytes20(hex"\([0-9a-f]*\)")).*/\1/p' adapter/Pins.sol)
evmrun prof .adder/out/airbender.hex file:.adder/measure/proof.hex "0x$sat=.adder/out/sat_0.hex"
```

Foundry checks empty input and the proof extended with 12 zero bytes.
The build with loop and decoder optimizations used both rejection cases
for layout selection.
The `Pins.sol` diff checks whether the new build matches the recorded
deployment. Review any differences before comparing measurements.

To replay the same raw bytes directly in Lean after building
the source modules, run the following from this benchmark directory.

```sh
(
  cd .adder
  mkdir -p replay
  lake env lean -R ../src -o replay/Main.olean ../src/Main.lean
  lake env sh -c 'export LEAN_PATH="replay:$LEAN_PATH"; lean --run ../test/Replay.lean'
)
```
