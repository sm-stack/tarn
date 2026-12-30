# Tarn

**Easy to prove. Cheaper than Solidity, generated Yul, and hand-written asm.**

Verified, optimized EVM bytecode. Write imperative `tarn_do` in Lean 4 and get
profile-guided bytecode with a kernel-checked theorem proving exact equivalence
for every call.

[Documentation](https://sm-stack.github.io/tarn/) ·
[Benchmarks](https://sm-stack.github.io/tarn/benchmarks/overview) ·
[Quickstart](https://sm-stack.github.io/tarn/getting-started/quickstart) ·
[Releases](https://github.com/sm-stack/tarn/releases) ·
[Agent Skill](skills/tarn/SKILL.md)

```lean
import Tarn.Prelude
open Tarn.Surface

@[external]
def add (a b : U256) : Pure U256 := tarn_do
  require! b != 0, stringPayload "zero increment"
  let sum ← a + b
  return sum
```

Every build emits `Verified.bytecode` with axioms strictly `[propext, Quot.sound]`
(zero `sorry`, zero `native_decide`, zero `solc` in the trust chain):

```lean
∀ (cd : Tarn.Tx.TxCall) (own : Tarn.Tx.Own),
  Tarn.EVM.Runs cd own Verified.code (Tarn.EVM.ended own (Tarn.Outcome.of (add.entry cd.toCall)))
```

## Benchmarks

The 11 stateless runtimes below passed `leanchecker --fresh` replay and differential
Forge/revm testing. Execution gas excludes transaction base and calldata charges;
runtime sizes exclude creation code.

| Benchmark | Domain | Tarn gas | Baseline | Delta | Runtime |
| --- | --- | ---: | --- | ---: | ---: |
| [leanXMSS-160](benchmarks/lean-xmss-160/README.md) | Post-Quantum | **14,785** | Upstream Geas (19,635 on `key0_0`) | **-24.70%** | 8,653 B |
| [leanSPHINCS-144](benchmarks/lean-sphincs-144/README.md) | Post-Quantum | **70,642** | Official Solidity (81,822) · ZeroDev asm (70,681) | **-13.7% / -39 gas** | 21,690 B |
| [leanSPHINCS-160](benchmarks/lean-sphincs-160/README.md) | Post-Quantum | **79,204** | Upstream Solidity (90,020, 10-call mean) | **-12.0%** | 24,558 B |
| [ML-DSA-44](benchmarks/mldsa/README.md) | Post-Quantum | **1,597,079** | Fireblocks Solidity (1,725,817, 100-KAT mean) | **-7.46%** | 19,831 B |
| [Falcon-512](benchmarks/falcon512/README.md) | Post-Quantum | **829,083** | ZKNOX `ETHFALCON` hand-tuned Yul (1,337,449, 100-KAT mean) | **-38.01%** | 4,675 B |
| [Airbender v3](benchmarks/airbender/README.md) | ZK (STARK) | **3,216,788** | ZKsync published generated Yul (3,656,477, wrapped) | **-12.02%** | 43,443 B (2) · 44,033 B wrapped (3) |
| [Ziren STARK](benchmarks/ziren/README.md) | ZK (STARK) | **9,482,853** | OPSuccinct Solidity (10,580,055 raw · 13.6× smaller deploy) | **-10.37%** | 48,690 B (3) |
| [Lighter PLONK](benchmarks/zklighter/README.md) | ZK (PLONK) | **354,160** | Lighter Solidity (357,074 · 95.2% precompile-bound) | **-0.82%** | 10,281 B |
| [Curve StableSwap-NG](benchmarks/curve-stableswap/README.md) | DeFi | **35,626** | `solc 0.8.30 --via-ir` (74,150 across 13 fixtures) | **-52.0%** | 2,272 B |
| [Broadcaster](benchmarks/broadcaster/README.md) | Storage Proof | **191,850** | Open Intents Solidity (796,502, mainnet slot 2) | **-75.9% (4.15×)** | 3,638 B |
| [Nitro P-384](benchmarks/nitro-p384/README.md) | ECDSA | **12,859,968** | Base Solidity hinted (24,749,459, 5 sigs) · hintless Jacobian: 23,692,207 (-98.15% calldata) | **-48.04%** | 4,796 B / 7,562 B |

### Stateful Contracts & Libraries

Whole stateful contracts and core libraries are also benchmarked against their
upstream originals (one representative call per row below). Execution gas is
transaction gas minus the gas of an identical transaction to a bare `STOP`
contract. Each baseline is the lowest-gas build of the upstream original for
that call, and the runtime column compares Tarn against the smallest upstream
build:

| Contract | Sample call | Tarn gas | Baseline | Delta | Lowest in | Runtime |
| --- | --- | ---: | --- | ---: | --- | ---: |
| [ERC-20](benchmarks/erc20/README.md) | `transfer` (existing holder, 200 runs) | **12,111** | Solady (12,409) | **-2.4%** | All but `totalSupply` and `decimals` (at 200 runs) | **1,292 B** / 1,791 B |
| [Morpho Blue](benchmarks/morpho-blue/README.md) | `supply` | **72,812** | `solc 0.8.19 --via-ir` (77,531) | **-6.1%** | Every row | **11,568 B** / 12,746 B |
| [Safe v1.4.1](benchmarks/safe/README.md) | `execTransaction`, 2 signatures | **32,440** | `solc 0.8.34 --via-ir` (34,464) | **-5.9%** | 96 of 98 calls | 16,466 B / **10,429 B** |
| [Seaport 1.6 (basic orders)](benchmarks/seaport/README.md) | ETH to ERC721, 1 recipient | **61,418** | `solc 0.8.24 --via-ir` (62,388) | **-1.6%** | 38 of 39 calls | 17,655 B / **7,333 B** |
| [Uniswap v3 (pool math)](benchmarks/uniswap-v3/README.md) | `computeSwapStep`, input ends, token0 | **2,126** | `solc 0.8.34 --via-ir` (3,006) | **-29.3%** | All 30 calls | 8,256 B / **5,506 B** |
| [Solady libraries](benchmarks/solady/README.md) | `fullMulDiv` (512-bit) | **602** | `solc 0.8.34 --via-ir` (759) | **-20.7%** | 71 of 77 methods | `FixedPointMathLib`: 2,069 B / **1,847 B** |

Seaport and Uniswap v3 cover only the named subsets (basic orders and pool math,
respectively). The ERC-20 row compares builds at 200 optimizer runs (at 2,000
runs, Solady uses 12,397 gas on `transfer` and beats Tarn by 1 gas on
`approve`). The 77 Solady methods exclude `copy` (which improves in gas) and
`sort`, `insertionSort`, `hasDuplicate`, Base64, and `sha2` (which regress in
gas across many rows). Six stateful Solady contracts are benchmarked separately
in [benchmarks/solady/STATEFUL.md](benchmarks/solady/STATEFUL.md). Each
benchmark README reports every measured call (including losing rows) and exact
proof scope: bytecode equivalence to the Lean source for all benchmarks, plus
functional specifications for all except Safe v1.4.1.

Full methodology, encoding notes, tradeoffs (such as `leanXMSS-160` vs upstream
Geas, `Airbender` wrapped vs raw, and `Falcon-512` on-chain decompression),
SHA-256 digests, and reproduction commands live in
[benchmarks/README.md](benchmarks/README.md) and the
[Benchmark Docs](https://sm-stack.github.io/tarn/benchmarks/overview).

## Quickstart

Install [elan](https://github.com/leanprover/elan) (auto-fetches pinned Lean
4.36.0) and optional [Foundry](https://getfoundry.sh/), then either download a
prebuilt `tarn` tarball from [GitHub Releases](https://github.com/sm-stack/tarn/releases)
or build from source:

```sh
git clone https://github.com/sm-stack/tarn && cd tarn
cargo build --release -p tarn-lang
export PATH="$PWD/target/release:$PATH"
```

Create, compile, verify, and audit a project:

```sh
tarn init sum && cd sum  # with a tarn built from source: tarn init sum --local
tarn test              # run the [[test]] cases of Tarn.toml in revm
tarn build             # compile, prove, and write ISum.sol and SumDeploy.sol to .tarn/out
tarn audit --summary   # review selectors, handlers, head words and dynamic offsets
tarn audit             # replay the proof afresh and compare the runtime with it
forge test -vv
```

A release binary's `tarn init` pins the Tarn library to that release's commit;
with `--local`, a `tarn` built from source uses its local checkout.

For a stateful contract with storage and events, start with
`tarn init --tx mycounter` and follow the
[stateful tutorial](docs/user-guide.md#tutorial-your-first-stateful-contract).
Stateful projects were added after `v0.1.0-beta.1`, so build `tarn` from source.

See the [Quickstart](https://sm-stack.github.io/tarn/getting-started/quickstart)
and [User Guide](docs/user-guide.md) for `Tarn.Spec` proofs, `[[profile]]` PGO,
and on-chain `tarn audit deployed.hex`.

## Verification, Scope & Limits

- **Translation validation**: an untrusted Rust optimizer searches layouts and
  emits a witness; a sound checker in Lean (`formal/Tarn/Check.lean`) verifies
  the chosen bytes inside Lean's kernel. `tarn audit` checks 29 SHA-256 pins for
  a stateless project and 97 for a stateful project, including the
  [library and its macros](CLAUDE.md#trust-boundary) audited once per
  version, enforces `[propext, Quot.sound]`, and replays with
  `leanchecker --fresh` (plus optional `--checker both` dual-kernel replay with
  `leap-kernel` on stateless projects).
  See the [TCB reading guide](docs/tcb-guide.md) for the exact files to review,
  in order.
- For standard `@[external]` contracts, `tarn audit --summary` shows the routing
  table used by [`Tarn.ABI.dispatch`](formal/Tarn/Surface/Dispatch.lean).
  `tarn build` generates `Verified.encodedCall` to relate a canonical
  [Solidity ABI](formal/Tarn/SolidityABI.lean) call to the selected handler.
- **Level 3 zero-compiler-TCB composition**: on `lean-xmss-160`,
  [Composition.lean](benchmarks/lean-xmss-160/bridge/Composition.lean) composes
  Ethereum's [EthLib](bridges/ethlib/README.md) frame execution with the shared
  148-line [SolidityABI](bridges/abi/README.md) codec and upstream
  `ethereum/lean-xmss` `Spec.verify` (zero `Tarn.*`, `Verified.*`, or
  per-contract ABI definitions in the theorem statement, enforced by a
  build-time closure guard).
- **Current scope**: stateless `Pure` contracts (verifiers, math kernels,
  precompiles, multi-contract satellite splits) and
  [stateful ones](docs/user-guide.md#tutorial-your-first-stateful-contract)
  (storage, events, `msg.sender`, external calls, constructors). Hegota EIP-8141
  Frame transactions are on the
  [roadmap](https://sm-stack.github.io/tarn/reference/limits#roadmap).
- **Model boundaries**: `Verified.bytecode` proves gasless functional
  equivalence under `Machine.lean`. Gas sufficiency, physical memory limits, the
  1,024-word stack limit, and EIP-150 63/64 `STATICCALL` gas forwarding sit
  outside the theorem (generated code reverts on status `0` by default;
  `Precompiles.tryWord` explicitly opts into local fallback). See
  [TCB & Axiom Policy](https://sm-stack.github.io/tarn/verification/tcb-and-axioms),
  the [shared ABI codec](bridges/abi/README.md), and the
  [EthLib bridge](bridges/ethlib/README.md).

## AI Agent Skills (Claude Code & Codex)

```sh
# Universal installer (Claude Code, OpenAI Codex, Cursor, etc.)
npx skills add sm-stack/tarn
```

Or install directly inside Claude Code as a plugin:

```text
/plugin marketplace add sm-stack/tarn
/plugin install tarn@tarn
```

## Repository Layout & Local Checks

| Path | Contents |
| --- | --- |
| [src/](src/) | Rust CLI (`tarn`), project driver, untrusted optimizer, and codegen |
| [formal/](formal/) | Lean 4 semantics, `tarn_do` frontend, checker, soundness proofs, and `Tarn.Spec` |
| [evmrun/](evmrun/) | Local revm execution and gas profiler |
| [benchmarks/](benchmarks/README.md) | 11 verified stateless benchmarks, plus ERC-20, Morpho Blue, Safe v1.4.1, Seaport 1.6 basic orders, Uniswap v3 pool math, and Solady libraries benchmarked against their originals |
| [bridges/](bridges/ethlib/README.md) | Optional external EthLib EVM bridge (`bridges/ethlib`) and shared 148-line ABI codec (`bridges/abi`) |
| [examples/](examples/README.md) | Worked contracts and low-level kernels |
| [tests/](tests/) | Kernel suites and compiler regression fixtures |
| [website/](website/) | Public Vocs documentation site (isolated from compiler builds) |
| [skills/tarn/](skills/tarn/SKILL.md) | Agent skill for Claude Code, Codex, and open agents |

```sh
export LEAN_NUM_THREADS=2 CHECK_JOBS=2 CARGO_BUILD_JOBS=2 RAYON_NUM_THREADS=2
make build && make check
```

## License

Dual-licensed under [MIT](LICENSE-MIT) or [Apache-2.0](LICENSE-APACHE), at your
option. See [NOTICE](NOTICE) for attribution.
