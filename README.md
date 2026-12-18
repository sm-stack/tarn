# Tarn

Tarn is an optimizing compiler from Lean 4 to Osaka EVM bytecode.
Write a stateless function, compile it, and get a Lean theorem that the
exact runtime bytes implement your function for every modeled call.

[Quickstart](#quickstart) · [User guide](docs/user-guide.md) ·
[Examples](examples/README.md) · [Benchmarks](benchmarks/README.md) ·
[Documentation](docs/README.md)

```lean
import Tarn.Prelude
open Tarn.Surface

@[external]
def add (a b : U256) : View U256 := tarn_do
  require! b != 0, stringPayload "zero increment"
  let sum ← a + b
  return sum
```

Tarn infers `add(uint256,uint256)` from the declaration. It checks the
selector and call value, decodes the arguments and encodes the result.
Short calls, unknown selectors and nonzero call values revert. The starter
also rejects a zero increment and checks for overflow. The proof covers
each of these paths.

## Where it fits

Tarn is a language for verified stateless components, including verifiers
and math kernels that other contracts call.
Examples include signature verification, storage proofs, Merkle paths and
fixed-point arithmetic. A project can expose several entry points.

- Read words, byte slices and nested arrays from calldata.
- Use 256-bit operations, modular arithmetic, bounded loops and local arrays.
- Hash packed data, call supported precompiles and return custom errors.
- Deploy one runtime or split a large verifier across pinned contracts.

Tarn currently targets stateless/view contracts. It does not yet support
contract storage (`SLOAD`/`SSTORE`), transient storage, events (`LOG*`),
`msg.sender` or state-modifying external `CALL`. Keep state transitions,
access control and protocol integration in the calling application.

In `Tarn.Surface`, binary arithmetic on `U256`, `I128` and `I256` checks
for overflow and division by zero. On `IntN 8`, `127 + 1` reverts with
`Panic(0x11)` by default. It wraps to `-128` inside `unchecked do` or
with `open scoped Tarn.Surface.Unchecked`. Use `Word` for modular kernels.
`Nat` retains Lean’s mathematical semantics. See the
[user guide](docs/user-guide.md#choose-a-numeric-type) for checked
expressions and array access.

## Eleven verified Osaka benchmarks

All eleven benchmarks passed fresh kernel replay (`leanchecker --fresh`),
including both Lighter keys. The last column shows passing Forge tests.
Execution gas excludes transaction base and calldata charges. Runtime
sizes exclude creation code.

| Benchmark and fixtures | Execution gas | Verified runtime | Comparison | Proof modules | Forge |
| --- | ---: | ---: | --- | ---: | ---: |
| [Broadcaster](benchmarks/broadcaster/README.md) · mainnet slot 2 | 191,844 | 3,629 B | Solidity used 796,502 gas (4.15× as much, a 75.9% saving for Tarn). Slot 5 used 191,425 gas in Tarn. | 35 | 3/3 |
| [Falcon-512](benchmarks/falcon512/README.md) · ETHFALCON 100 KATs / KAT 16 | 829,083 mean / 827,495 KAT 16 | 4,675 B | ZKNOX `ZKNOX_ethfalcon.sol` (Solidity + hand-tuned Yul, `solc 0.8.25`, 10k runs, Osaka) used 1,337,449 mean (−38.01% for Tarn) and 1,335,452 on KAT 16 (−38.04%) in 7,136 B. Tarn uses packed calldata and decompresses `s2` on-chain; ZKNOX uses Solidity ABI with pre-decompressed `s2`. | 10 | 3/3 |
| [leanSPHINCS-144](benchmarks/lean-sphincs-144/README.md) · `key0_0` | 70,642 | 21,690 B | 13.7% below official Solidity (81,822) and 39 gas below hand-tuned ZeroDev (70,681). The `kat` fixture used 70,629 gas. | 219 | 4/4 |
| [leanSPHINCS-160](benchmarks/lean-sphincs-160/README.md) · `key0_0` | 79,193 | 24,558 B | Ten valid calls averaged 79,203.9 gas vs 90,019.8 for Solidity (−12.0%). Solidity rejected bad checksums more cheaply by exiting early. Only 18 B remain under EIP-170. | 190 | 12/12 |
| [ML-DSA-44](benchmarks/mldsa/README.md) · `seed` | 1,124,853 kernel / 1,131,367 adapted | 19,843 B kernel | Tarn used less gas on 100/100 KATs, totaling 160,591,095 gas vs 172,581,722 for Fireblocks (−6.95%). | 38 | 15/15 |
| [Lighter BLS12-381 PLONK](benchmarks/zklighter/README.md) · batches 293213 and 293211 | 354,160 | 10,281 B | Solidity used 357,074 gas (−0.82% for Tarn) and 8,073 B. | 55 per key | 12/12 |
| [Ziren STARK](benchmarks/ziren/README.md) · `CompactShrink` | **9,508,168** raw / 9,811,299 Mode 3 | 47,046 B across 2 contracts | OPSuccinct used 10,580,055 gas raw (−10.13% for Tarn) and 10,790,610 in Mode 3 (−9.08%). | 261 | 5/5 |
| [Airbender v3](benchmarks/airbender/README.md) · `ethproofs_soundcalc` | **3,219,073** wrapped / 3,056,812 raw | 43,045 B across 2 contracts (raw) | The wrapped call used 3,219,073 gas vs 3,656,477 for ZKsync’s published verifier (generated Yul via `solc --via-ir`, −11.96%). The raw figure (−16.40%) omits the adapter and first registry mark. | 133 | 54/54 |
| [Curve StableSwap-NG Math](benchmarks/curve-stableswap/README.md) · 13 fixtures covering `get_D`, `get_y` and `get_y_D` on 2-, 3- and 4-coin pools plus `exp` | 35,626 total | 2,272 B | Solidity 0.8.30 (`--via-ir`) used 74,150 gas (−52.0% for Tarn) and 2,825 B. | 11 | 14/14 (5 × 512 = 2,560 fuzz runs) |
| [leanXMSS](benchmarks/lean-xmss/README.md) | 13,137 | 7,940 B | Tarn saved 9.79% vs EF Yul (14,563), 26.69% vs sys-asm (17,920) and 94.45% vs Solidity (236,633). Its 7,940 B runtime exceeds sys-asm (702 B) and Solidity (2,724 B). | 62 | 2/2 |
| [Nitro P-384](benchmarks/nitro-p384/README.md) · 5 signatures | 13,866,000 hinted (~2.77M/sig) / 27,183,950 Jacobian (~5.44M/sig) | 4,017 B / 4,896 B | Hinted saved 43.97% vs Base Solidity (24,749,459). Jacobian is a separate hintless mechanism (2,580 B calldata, −98.15% vs hinted; no hintless baseline in Base). | 33 / 32 | 18/18 combined |

<details>
<summary>Audited runtime SHA-256 digests</summary>

| Decoded runtime | SHA-256 |
| --- | --- |
| Broadcaster | `97030fb1322f7750aa3372b465751e82ecf829ab07315d7fd6cab26f97842fb7` |
| Falcon-512 | `0ecae535863f9047f147294eea6d81c971cded1e2af1acf41ba186e3bbbd74c1` |
| Curve StableSwap-NG Math | `e9d5c34a8d87c8f89ca399ba9774816eb1d9098500137ed3beecc932f6ae821a` |
| ML-DSA-44 | `7a0d3c7c0beabc64c0d91c1968172a676a498506812fc86f32609ae962532a49` |
| Lighter · Ethereum | `4a8056fa5d253eb78990f91290aa7bd32c0c4958f2f465840fecf29632992d2d` |
| Lighter · GitHub | `c00a634b38445c4a175034123042348ab0d3fddda3d54f2a2a607aba4595bc7a` |
| Ziren · Main | `5bad6bab25864ad9014f69d175f263b53d931b9be49c5b878f6c4db8dee4408f` |
| Ziren · satellite | `7d08b02787cd457e655750792139f3a0b09a0d57d02732542958967674e79335` |
| Airbender · Main | `02a374c1f38a22e3fcb64c42212bc265edf0641b0c20ff14f2c97d886aab0f72` |
| Airbender · satellite | `1c3baaf4f33bba3658fee685d81ca7b62209643512b40b05b811c2936fb86765` |
| leanXMSS | `3e5d7a936b816d66e56567bc9073493533ca38a32d7643178aff8363b221e430` |
| Nitro P-384 · hinted | `dcf29960018f03a96d5eab70885f567f0be061b992f8e71936b072c98f740bc0` |
| Nitro P-384 · Jacobian | `2f077403e3b855fe9622b513543288c9ebfb227dbd0c74deafa469539d84582e` |

</details>

### What changes the comparison

Each project uses its own call format and meter. The optimizer can use the
measured inputs to select a layout. Compilation proofs establish runtime
agreement with Lean source. Gas, deployment and protocol correctness
require separate evidence.

- **Broadcaster** checks a supplied block hash. The 45 vectors ran on Lean,
  Anvil and revm. Five expected differences from Solidity cover one inline
  proof and four malformed encodings.
- **Falcon-512** uses a prepared key and ETHFALCON’s Keccak-CTR variant.
  Coverage includes 5,000 differential cases. All 512 noncanonical keys reverted.
- **leanSPHINCS-144** uses the Lean source as written. The ZeroDev
  comparison applies to the valid `key0_0` call. Malformed inputs can
  change the ranking.
- **leanSPHINCS-160** covers 37 vectors and 552,000 single-bit mutations.
  SHA-256 digests of the Correctness and Security files match upstream
  `ethereum/lean-sphincs/formal`. The [soundness bridge](benchmarks/lean-sphincs-160/bridge/Bridge.lean)
  proves that for every call with matching oracles, returning one
  implies valid ABI input and upstream acceptance. Exact boolean equivalence
  requires canonical calls.
- **ML-DSA-44** includes a separate 483 B Solidity adapter in the adapted
  seed and KAT comparisons. The adapter lies outside the theorem. With it,
  Tarn saved 86,578 gas on the seed call against Fireblocks (1,217,945 gas)
  and 11,990,627 gas across the 100 KATs. Both implementations use prepared
  keys. Measurements exclude registration, key preparation and deployment.
- **Lighter** spends 95.2% of execution gas on precompiles for batch 293213.
  Both proofs pass with the Ethereum mainnet key and fail with the GitHub
  key, matching the corresponding Solidity builds.
- **Ziren** compiles directly from the checked-in Lean source.
  Both encodings use the same 206 KB proof. Tarn saved 1,071,887 gas raw
  and 979,311 gas in Mode 3 against OPSuccinct. Mode 3 includes the 985 B
  ZeroRuns Solidity wrapper, bringing the total to 48,031 B. The wrapper
  lies outside the raw theorem. Including base and calldata charges, Anvil
  receipts show 12,703,392 gas raw and 12,667,519 in Mode 3. Raw deployment
  costs 10,225,296 gas for Tarn vs 144,547,894 for OPSuccinct, which
  uses 48 satellites (658,679 B including the main contract).
- **Airbender** uses one 109,268 B registry proof. The wrapped call includes
  the 590 B `IVerificationRegistry` adapter (43,635 B total runtime) and
  the first registry mark. Both sit outside the raw theorem.
- **Curve StableSwap-NG Math** uses 40.1–55.7% less gas in Tarn than in
  Solidity across the nine pool calls (33,990 vs 71,782 gas). The four `exp`
  calls cost 1,636 gas in Tarn vs 2,368 in Solidity. Tarn’s runtime is
  553 B smaller (2,272 B vs 2,825 B).

See the [comparison and reproduction guide](benchmarks/README.md) for
the baselines, input provenance and per-project commands.

## Quickstart

Install Rust with Cargo and [elan](https://github.com/leanprover/elan).
Lake uses the [pinned Lean 4.36.0 toolchain](formal/lean-toolchain).
The first build downloads the toolchain if needed and compiles the library.

From the repository root, build the CLI and create a project named `sum`.

```sh
export LEAN_NUM_THREADS=2 CHECK_JOBS=2 CARGO_BUILD_JOBS=2 RAYON_NUM_THREADS=2
cargo build --release -p tarn-lang
export PATH="$PWD/target/release:$PATH"
tarn doctor
make lean
tarn init sum
cd sum
```

The starter contains the `add` function above in `src/Main.lean`.
Its `Tarn.toml` defines a successful call and a short call that must revert.

```sh
tarn ship
tarn profile
```

`tarn ship` runs check, test, build, inspect, verify and audit in order.
List [user theorems](docs/user-guide.md#include-application-proofs-in-ship-and-audit)
in `Tarn.toml` to see their axioms after replay.

| Command | What to look for |
| --- | --- |
| `tarn test` | Two passing calls in revm using a fast build. |
| `tarn build` | The selected release runtime and its deployed size. |
| `tarn profile` | Execution gas per input for the selected runtime. |
| `tarn inspect` | The expanded entry, safety notes and axioms. Use `--expanded` to read the Core operations with implicit arguments and proofs hidden. |
| `tarn verify` | The theorem, runtime digest and rejection of two altered runtimes. |
| `tarn audit` | A byte comparison, compiled theorem type check and fresh kernel replay. |

### Output forms

The generated project lives under `.tarn/`. Edit the source and manifest
and rebuild after changes. Keep the proof inputs with the selected runtime.

| File | Purpose |
| --- | --- |
| `.tarn/out/sum.hex` | Runtime bytes covered by the theorem |
| `.tarn/out/sum.creation.hex` | Creation code for deployment |
| `.tarn/out/sum.abi.json` | ABI for callers |
| `.tarn/Statements.lean` | Generated proof statement |

Run `tarn export --sol` to generate a standalone Solidity integration file.
For a deployed contract, retrieve its runtime and pass it to the auditor.

```sh
cast code "$ADDRESS" --rpc-url "$RPC_URL" > deployed.hex
tarn audit deployed.hex
```

Use the implementation address when a proxy delegates execution. For a
bundle, also [check each satellite](docs/user-guide.md#build-and-deploy-a-bundle)
at the same block. Tarn audits local files and supplied bytes offline.

## How it is trusted

The Rust optimizer searches for inexpensive layouts. Lean checks a witness
for the chosen bytes using a [proved checker](formal/Tarn/Check.lean).
A compiler bug can prevent a proof from succeeding. The optimizer has no
authority to certify its own output.

For an `@[external]` contract, the theorem compares the runtime with the
generated dispatcher (`add.entry` in the starter, `contract.entry` by default). Review two layers to understand what it proves.

| Layer | Files and physical line counts | What to review |
| --- | --- | --- |
| **Core Semantic TCB** (1,529 lines) | [Lang.lean](formal/Tarn/Lang.lean) 714, [Plain.lean](formal/Tarn/Plain.lean) 245, [Evm.lean](formal/Tarn/Evm.lean) 457, [Core.lean](formal/Tarn/Core.lean) 113 | Calls, outcomes, Core/source operations and EVM execution |
| **Surface / ABI Specification Layer** (1,697 lines) | [PreludeSpec.lean](formal/Tarn/Surface/PreludeSpec.lean) 472, [Types.lean](formal/Tarn/Surface/Types.lean) 275, [Cursor.lean](formal/Tarn/Surface/Cursor.lean) 151, [PreludeABI.lean](formal/Tarn/Surface/PreludeABI.lean) 148, [DynamicReturn.lean](formal/Tarn/Surface/DynamicReturn.lean) 400, [Precompiles.lean](formal/Tarn/Precompiles.lean) 251 | Selector dispatch, input checks, typed values, return encoding and precompile behavior |

These are whole-file counts (`wc -l`), including comments, proofs and syntax.
Tarn rejects `STATICCALL` when `addr ≥ 2^160` and requires each `PUSH`
immediate byte to be `< 256`. `Precompiles.lean` has no direct or
transitive dependency on `Kernel.lean`.

Review the definitions your entry uses, including [View.lean](formal/Tarn/Surface/View.lean)
(37 additional lines) for `View` handlers and
[Checked.lean](formal/Tarn/Surface/Checked.lean) (158 additional lines)
for arithmetic and bounds checks. The macros and elaborators in
[Prelude.lean](formal/Tarn/Prelude.lean) and
[Forward.lean](formal/Tarn/Surface/Forward.lean) sit outside the Core
Semantic TCB. Use `tarn inspect --expanded` to review the generated
dispatcher and `tarn_do` operations. Prove application properties with
[`Tarn.Spec`](formal/Tarn/Spec.lean).

Lean's kernel, the selected toolchain and the reviewed definitions matter.
The verified path uses no `native_decide`. The compilation theorem’s allowed axioms are
exactly `[propext, Quot.sound]`. **solc is outside the trusted computing
base** for the runtime. Review Solidity callers and adapters separately.

For the starter, `Verified.bytecode` states the following proposition.

```lean
∀ cd : Tarn.Call, Tarn.Runs cd Verified.code (Tarn.Outcome.of (add.entry cd))
```

`Tarn.Spec`’s `Succeeds.runs` and `OnSuccess.returns` apply directly to this
`Runs cd code (Outcome.of (entry cd))` form. A theorem with satellite pins
or an `entry.response` result needs a separate argument first.

The [kernel checks](docs/design/kernel-check.md) and
[audit procedure](docs/user-guide.md#audit-a-deployment) explain how to
inspect the statement and compare the runtime and core file digests.

### Limits

The theorem relates the runtime to the Lean entry under Tarn's EVM model.
You still need to establish that the source implements the intended protocol.
Hashes and precompiles come from the modeled chain. External code dependencies
require the specified bytes at the specified addresses.

Tarn proves **gasless functional equivalence**. `Evm.lean` omits gas
accounting to keep the core small. Gas sufficiency, physical memory bounds
and the EVM stack limit sit outside the theorem.

In this gasless model, `STATICCALL` sets status 1 when a precompile or
satellite returns successfully. A failed precompile or reverting satellite
sets status 0. On chain, EIP-150’s 63/64 rule can leave the caller enough
gas to continue after a callee runs out of gas. Generated code enforces
**status 0 ⇒ REVERT** by default. [`Precompiles.tryWord`](docs/user-guide.md#call-an-osaka-precompile)
explicitly opts one call into handling that failure. Its `none` arm can run
on valid input if the caller supplies too little gas.

The [EthLib bridge](bridges/ethlib/README.md) proves Osaka refinement for
successful executions under its call-failure discipline. Its no-forgery
result covers arbitrary gas, including failures under the 63/64 rule.
Fetch the pinned sources once with `bridges/ethlib/fetch.sh`, then run
`make check-bridge` to check the proofs and 36 `#guard_msgs` pins. This
separate target fails if the sources are missing. `make check` stays offline.

Benchmark gas depends on the inputs and optimizer workload.
Review projects before building them. Lake and Lean elaboration can run code.

## Repository layout

| Path | Contents |
| --- | --- |
| [src/](src/) | Rust CLI, project driver, optimizer and code generation |
| [formal/](formal/) | Lean semantics, frontend, checker and soundness proofs |
| [evmrun/](evmrun/) | Osaka execution and measurement with revm |
| [benchmarks/](benchmarks/README.md) | Eleven verified Osaka benchmarks and reproduction instructions |
| [examples/](examples/README.md) | Small contracts and worked kernels |
| [tests/](tests/) | Six kernel suites and [compiler fixtures](tests/fixtures/README.md) |
| [docs/](docs/README.md) | User guide and compiler design |
| [website/](website/) | Public Vocs documentation site |
| [skills/tarn/](skills/tarn/SKILL.md) | Agent skill for Claude Code, Codex, and open agents |

## Run

For repository checks, install [Foundry](https://getfoundry.sh/) and run
these commands from the checkout with the thread limits above.

```sh
make build
make check
make -C tests/fixtures bench
```

The last command compares graphs, bytes, results and gas for the high-level
examples after the checks have built them. The eleven application benchmarks
have separate reproduction instructions.

See [how to add an example](docs/starting-an-example.md) and
[browse the examples](examples/README.md).

## AI Agent Skills (Claude Code & Codex)

Install the Tarn skill so coding agents can write `tarn_do` contracts, debug
layouts, write `Tarn.Spec` proofs, and audit bytecode:

```sh
# Universal installer (Claude Code, OpenAI Codex, Cursor, etc.)
npx skills add sm-stack/tarn
```

Or install directly inside Claude Code as a plugin:

```text
/plugin marketplace add sm-stack/tarn
/plugin install tarn@tarn
```

## License

Tarn is available under [MIT](LICENSE-MIT) or [Apache-2.0](LICENSE-APACHE),
at your option. See [NOTICE](NOTICE) for attribution.
