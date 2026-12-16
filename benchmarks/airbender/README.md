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

On compiler `196119a` (c-14a + c-14b), the [adapter](adapter/AirbenderAdapter.sol)
saves **19,408 execution gas (0.53%)** on the first registry mark for the
109,268-byte fixture. Deployment costs **1,761,477 gas more** than the
published verifier and setup. The raw call omits reporting and saves
181,669 gas (4.97%) against the published path.

| Path | Execution gas | Receipt gas | Deploy gas | Runtime bytes | Contracts |
|---|---:|---:|---:|---:|---:|
| Published verifier + setup | 3,656,477 | 5,416,633 | 8,115,905 | 37,055 | 2 |
| Raw before c-14 | 3,463,572 | 5,223,728 | 9,603,923 | 44,172 | 2 |
| Raw at `196119a` | 3,474,808 | 5,234,964 | 9,688,188 | 44,575 | 2 |
| With adapter before c-14 | 3,625,833 | 5,385,989 | 9,793,349 | 44,762 | 3 |
| With adapter at `196119a` | 3,637,069 | 5,397,225 | 9,877,382 | 45,164 | 3 |

The pre-c-14 rows replay the saved `f37ea0b` bundle for the same Lean
sources and fixture. Both Adder paths increased by **11,236 gas** per
call. The adapter still adds 162,261 execution gas. Wrapped deployment
increased by 84,033 gas.

The registry is identical on both reporting paths. Each makes its first
mark in a fresh instance, including five storage writes and one event.
The registry and the preinstalled deterministic deployer are excluded
from size, deployment and contract counts. The published pair and the
adapter use creation transactions. Adder uses the CREATE2 proxy at
`0x4e59b44847b379578588920cA78FbF26c0B4956C` with salt zero.

| Component at `196119a` | Runtime bytes | Deploy gas |
|---|---:|---:|
| GkrWhirVerifier | 20,389 | 4,466,877 |
| Setup | 16,666 | 3,649,028 |
| Adder Main | 22,093 | 4,816,053 |
| Adder satellite | 22,482 | 4,872,135 |
| AirbenderAdapter | 589 | 189,194 |

[measure.py](measure.py) subtracts 1,760,156 base and calldata gas from
each Anvil receipt and checks the result against the Osaka revm profile.
In Foundry 1.7.1 the three named logs match execution gas with
`forge test -vv` and receipt gas with `--gas-report`. Whole-test totals
include harness work. Upstream's 5,418,107 receipt
predates its chain checks and metadata removal, as explained in its
[measurement notes](https://github.com/matter-labs/zksync-airbender/blob/cd299028a91b37fbe9f875de0986bae94c0990a1/verifier_evm/generated_contracts/README.md#local-receipt-measurements).

### Opcode X-ray

These are dynamic gas charges from `evmrun prof` for the successful raw
call, including the satellite. Stack shuffling counts `DUP*`, `SWAP*`
and `POP`. The `JUMP` row excludes conditional jumps and destinations.

| Operation | Before c-14 | `196119a` | Gas change |
|---|---:|---:|---:|
| Stack shuffling | 1,167,426 | 1,174,384 | +6,958 |
| Pushes | 600,653 | 603,752 | +3,099 |
| `MUL` | 264,955 | 264,955 | 0 |
| `MLOAD` | 80,457 | 81,039 | +582 |
| `MSTORE` | 51,691 | 52,277 | +586 |
| `JUMP` | 95,616 | 95,616 | 0 |

Stack shuffling and pushes account for 10,057 of the extra 11,236 gas.
The new code executes 194 more loads and 194 more stores. Copies add
the remaining 11 gas. Both builds execute 52,991 `MUL` and 11,952 `JUMP`
instructions. The same gas changes apply to the wrapped path.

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

The [setup generator](setup.py) checks the SHA-256 of the pinned manifest.
It extracts the 512 level-9 nodes, 16 cap words and 3,353 bytes of gate
records from the setup runtime. [Setup](src/Setup.lean) stores
each 25-byte frontier entry in one word. The term table includes zero
extension for the last cross-word load. The automatic split puts the
frontier and base gate evaluation in the satellite and the cap in Main.
The measurement script compares all three deployed regions byte for byte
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

## Verification at `196119a`

All 110 proof modules passed verification and fresh kernel replay.
The automatic split has no explicit proof weight cap. Main has weight
12,302 and the satellite has weight 1,678. The generator split Main's
proof into 72 chunks across 24 modules. The full manifest includes
102 Main modules and eight satellite modules.

`adder audit -j 2` checked the compiled type of `Verified.bytecode`,
matched the 22,093-byte Main runtime and the 22,482-byte satellite pin,
and ran `leanchecker --fresh AuditReplay`. Both tamper checks passed.
The only axioms are `[propext, Quot.sound]`.

| Check | Wall time (s) | Peak RSS (bytes) | Peak RSS (GiB) | Swaps |
|---|---:|---:|---:|---:|
| `adder test` | 44.64 | 2,483,093,504 | 2.313 | 0 |
| `adder build -j 2` | 145.21 | 2,479,439,872 | 2.309 | 0 |
| `forge test -vv --gas-report` | 1.74 | 95,256,576 | 0.089 | 0 |
| `python3 measure.py` | 0.61 | 36,700,160 | 0.034 | 0 |
| `Lean fixture replay` | 5.30 | 1,403,404,288 | 1.307 | 0 |
| `adder verify -j 2` | 246.18 | 2,964,586,496 | 2.761 | 0 |
| `adder audit -j 2` | 268.34 | 2,631,663,616 | 2.451 | 0 |

These are single runs on an Apple M4 Pro with 24 GiB RAM, Lean v4.36.0
and the prebuilt compiler and library. The macOS `/usr/bin/time -l`
maximum RSS is a per-process high-water mark. Concurrent workers can
use more in total. Verification rebuilt all 110 proof modules. Audit
reused generated files and replayed the entire import closure from scratch.

## Provenance

The reference is [matter-labs/zksync-airbender at cd299028](https://github.com/matter-labs/zksync-airbender/tree/cd299028a91b37fbe9f875de0986bae94c0990a1/verifier_evm)
on `av_gkr_compiler`. Under `verifier_evm/` the JSON files come from
`generated_contracts/ethproofs_soundcalc/merged/`. The binary fixtures
decode `single_tx_calldata.hex` and `verified_mark.hex` from
`debug_data/ethproofs_soundcalc/`, the inputs of the upstream merged tests.
See [the upstream license](fixtures/LICENSE-MIT).

## Reproduction

Use Lean v4.36.0, Rust, Python 3.11+, Foundry 1.7.1 and solc 0.8.36 for
the adapter and registry. The comparison deploys published creation bytes
(solc 0.8.38, via IR, one optimizer run, Osaka). Start at the Adder root.

```sh
export LEAN_NUM_THREADS=2 CHECK_JOBS=2 CARGO_BUILD_JOBS=2
cargo build --release -p adder -p evmrun
export PATH="$PWD/target/release:$PATH"
cd benchmarks/airbender
python3 setup.py
git diff --exit-code -- src/Setup.lean
adder test
adder build -j 2
python3 pins.py
git diff --exit-code -- adapter/Pins.sol
RAYON_NUM_THREADS=1 forge test -vv --gas-report
RAYON_NUM_THREADS=1 forge test -vv
python3 measure.py
adder verify -j 2
adder audit -j 2
```

The measurement script saves the three `evmrun prof` reports in
`.adder/measure/{published,raw,wrapped}.txt`. To repeat the raw profile
for this two-contract bundle, run

```sh
sat=$(python3 -c 'import json; print(json.load(open(".adder/out/bundle.json"))["satellites"][0]["address"])')
evmrun prof .adder/out/airbender.hex file:.adder/measure/proof.hex "0x$sat=.adder/out/sat_0.hex"
```

Adder manifest tests accept whole words with an optional four-byte selector.
The canonical payload ends 20 bytes into a word. The manifest tests empty
input and a full proof extended with 12 zero bytes. That case runs through
the last WHIR query and fails the length check before the terminal identity.
The optimizer uses both rejection cases for layout selection. Only the
exact payload in Lean, Forge and Anvil exercises the successful return.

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
