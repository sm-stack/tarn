# Airbender v3 on Tarn

[Lean entry](src/Main.lean) · [Build configuration](Tarn.toml) · [Differential tests](test/Airbender.t.sol)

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

## Previous stateless Osaka results

With the adapter and first registry mark, Tarn uses **3,216,788 gas vs
3,656,477** for the published verifier (−12.02%, or 439,689 gas saved).
Both paths report to the same registry. Wrapped deployment costs 1,525,597
gas more. The raw verifier uses **3,054,527 gas** (−16.46% against the
published path) because this measurement omits the adapter and registry
mark. The optimizer chose the layout using the same single
[109,268-byte proof](fixtures/proof.bin) used for measurement.

The [adapter](adapter/AirbenderAdapter.sol) adds **590 runtime bytes** with
the current [pins](adapter/Pins.sol), as measured in both the solc 0.8.36
artifact and the deployed code. The Lean theorem covers the raw
verifier under the satellite pin assumption. The adapter and registry are
outside that theorem.

| Path | Execution gas | Receipt gas | Deploy gas | Runtime bytes | Contracts |
|---|---:|---:|---:|---:|---:|
| Published verifier + setup | 3,656,477 | 5,416,633 | 8,115,905 | 37,055 | 2 |
| **Tarn wrapped** | **3,216,788** | **4,976,944** | **9,641,502** | **44,033** | **3** |
| **Tarn raw** | **3,054,527** | **4,814,683** | **9,452,040** | **43,443** | **2** |

The adapter and first registry mark add 162,261 execution gas.

The registry is identical on both reporting paths. Each makes its first
mark in a fresh instance, including five storage writes and one event.
The registry and the preinstalled deterministic deployer are excluded
from size, deployment and contract counts. The published pair and the
adapter use creation transactions. Tarn uses the CREATE2 proxy at
`0x4e59b44847b379578588920cA78FbF26c0B4956C` with salt zero.

| Current deployment | Runtime bytes | Deploy gas |
|---|---:|---:|
| GkrWhirVerifier | 20,389 | 4,466,877 |
| Setup | 16,666 | 3,649,028 |
| Tarn Main | 21,290 | 4,650,721 |
| Tarn satellite | 22,153 | 4,801,319 |
| AirbenderAdapter | 590 | 189,462 |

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

| Operation | Gas |
|---|---:|
| Stack shuffling | 1,001,051 |
| Pushes | 516,740 |
| `MUL` | 208,800 |
| `MLOAD` | 74,406 |
| `MSTORE` | 51,491 |
| `JUMP` | 67,552 |

The current build expands the pair decoder at its four call sites.
The raw call executes 8,444 unconditional jumps and 41,760 multiplications.
The table shows selected operations. Total gas includes memory expansion.

## Verifier

[Params](src/Params.lean) defines the 432-word state with `buffer!`. WHIR
reuses expired circuit storage while preserving the evaluation point.
The verifier decodes pairs of 123-bit field elements in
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
extension for the last cross-word load. The ordered compiler stores the
constant tables in a separate account and reads them with EXTCODECOPY.
The Rust helper compares all three deployed regions byte for byte
with the published data contract, including unopened frontier nodes.

The final PC and these arrays are constants of the Lean program.
The adapter checks the code hash
of each module at deployment and on every call, then passes the returned
words to the registry. The adapter and registry are outside the Lean theorem.

The generated `Verified.bytecode` theorem relates Main to the Lean program
for padded calldata with `cd.size + 29600 < 2^256` and the exact code at
each pinned address. The largest forwarded memory and stack prefix is
29,600 bytes. The bound prevents wraparound of the STATICCALL input size
and the pins cover both the executable pages and the ROM. The model takes hashes from the chain
and abstracts gas and memory limits. Protocol soundness and equivalence to
the upstream Yul are separate questions.

The [54 Forge tests](test/Airbender.t.sol) compare all three paths
with the upstream mark and check callback data, sender and registry refusal.
The published, raw and wrapped verifiers must return empty reverts for
mutations of registers, timestamps, padding, field elements, sumchecks,
nonces, paths, coefficients and input lengths. Other tests corrupt the PC,
frontier, cap and gate table in deployed code and exercise adapter pins
at construction and on calls.

## Previous Level 2 component bridge

The [ArkLib bridge](bridge/README.md) proves field correspondence with
`ZMod p`, scalar WHIR folding, 14-column linear claim batching, equality
weights and a quadratic sumcheck round. Under the satellite pin,
`AirBridge.bytecode_with_arklib_batch` expresses the raw program's result
using ArkLib's combined claim value in the actual handoff. It is built and
checked against the 43,443 B of this page.

The Keccak Fiat-Shamir transcript, Merkle cap wire format and RISC-V
circuit wiring remain at the Airbender spec layer. ArkLib's protocol
soundness results retain their own hypotheses. End-to-end soundness of
the deployed verifier remains open. See the [verification record](bridge/Verification.md)
for the bridge build, theorem inventory and axiom reports.

## Previous Level 3 EthLib execution

[`AirFrame.frame_result`](ethlib/README.md) carries the result to EthLib at
Osaka: a frame that runs the raw Main and ends without an error returned the
words that `verify` computes on its calldata, with EthLib's Keccak-256 for the
hash. The satellite's code at each call is a premise. The statement names the
Lean source and no upstream specification, so it is no claim about the
protocol. It is a package of its own, beside the ArkLib bridge, and CI does
not run it.

## Previous stateless verification results

The build accepted all 33 trials. All 153 proof modules passed
verification and fresh kernel replay.
The automatic split has no explicit proof weight cap. Main has weight
12,502 and the satellite has weight 1,519. The full manifest includes
145 Main modules and eight satellite modules.

`tarn audit -j 1` checked the compiled type of `Verified.bytecode`,
matched the 21,290-byte Main runtime and the 22,153-byte satellite pin,
and ran `leanchecker --fresh AuditReplay`. Both tamper checks passed.
The only axioms are `[propext, Quot.sound]`. All 54 Forge tests passed.

| Audited item | SHA-256 |
|---|---|
| Main runtime | `16cbd244c94cc6fe3ad67786c95e327d61fa4387700d5c5c7e2e453cdbbea575` |
| Satellite runtime | `9e1f235502e5189ba4d21de0359c41f649a72f3aa38b8671bdb3602a8fb21146` |
| Theorem statement | `4462582e46c1b617a8895e575dddeab45899e3d9c8e20aa631c2e7f47551ed54` |

| Original benchmark run | Wall time (s) |
|---|---:|
| `tarn test` | 46.70 |
| `tarn build --no-verify --strict-trials -j 2 --opt-jobs 2` | 569.83 |
| `tarn audit --summary` | 10.70 |
| `tarn build --proof-only -j 2` | 333.37 |
| `tarn audit -j 2` | 304.02 |
| `tarn test --profile` | 0.04 |
| `forge test -j 2 -vv` | 1.38 |
| Anvil measurement | 1.07 |

These are single runs on an Apple M4 Pro with 24 GiB RAM, Lean v4.36.0
and the prebuilt compiler and library. Verification used the incremental
Lake build. Audit reused generated files and replayed the entire import
closure from scratch.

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
(solc 0.8.38, via IR, one optimizer run, Osaka). Start at the Tarn root.

```sh
export ELAN_TOOLCHAIN="$(cat formal/lean-toolchain)" CARGO_BUILD_JOBS=2 RAYON_NUM_THREADS=2
export LEAN_NUM_THREADS=1 CHECK_JOBS=1
cargo build --release --workspace
export PATH="$PWD/target/release:$PATH"
cd benchmarks/airbender
tarn build
tarn audit --summary
tarn audit
cargo run --release -p bench -- airbender-pins
git diff --exit-code -- adapter/Pins.sol
forge test -j 2 -vv
cargo run --release -p bench -- airbender-measure
```

The Rust helper saves the three `evmrun prof` reports in
`.tarn/measure/{published,raw,wrapped}.txt`. To profile the raw program directly,
pass each satellite runtime at its pinned address.

```bash
args=()
i=0
while read -r sat; do
  args+=("0x$sat=out/sat_$i.hex")
  i=$((i+1))
done < <(jq -r '.satellites[].address' out/bundle.json)
evmrun prof out/airbender.hex file:.tarn/measure/proof.hex "${args[@]}"
```

Foundry checks empty input and the proof extended with 12 zero bytes.
The `Pins.sol` diff checks whether the new build matches the recorded
deployment. Review any differences before comparing measurements.

To replay the same raw bytes directly in Lean after building
the source modules, run the following from this benchmark directory.

```sh
(
  cd src
  lake build +Main
  lake env lean --run ../test/Replay.lean
)
```
