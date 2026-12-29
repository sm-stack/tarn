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

All 11 verified runtimes passed `leanchecker --fresh` replay and differential
Forge/revm testing. Execution gas excludes transaction base and calldata charges;
runtime sizes exclude creation code.

| Benchmark | Domain | Tarn gas | Baseline | Delta | Runtime |
| --- | --- | ---: | --- | ---: | ---: |
| [leanXMSS-160](benchmarks/lean-xmss-160/README.md) | Post-Quantum | **14,785** | Upstream Geas (19,635 on `key0_0`) | **-24.70%** | 8,653 B |
| [leanSPHINCS-144](benchmarks/lean-sphincs-144/README.md) | Post-Quantum | **70,642** | Official Solidity (81,822) · ZeroDev asm (70,681) | **-13.7% / -39 gas** | 21,690 B |
| [leanSPHINCS-160](benchmarks/lean-sphincs-160/README.md) | Post-Quantum | **79,204** | Upstream Solidity (90,020, 10-call mean) | **-12.0%** | 24,558 B |
| [ML-DSA-44](benchmarks/mldsa/README.md) | Post-Quantum | **1,597,079** | Fireblocks Solidity (1,725,817, 100-KAT mean) | **-7.46%** | 19,831 B |
| [Falcon-512](benchmarks/falcon512/README.md) | Post-Quantum | **829,083** | ZKNOX `ETHFALCON` hand-tuned Yul (1,337,449, 100-KAT mean) | **-38.01%** | 4,675 B |
| [Airbender v3](benchmarks/airbender/README.md) | ZK (STARK) | **3,216,788** | ZKsync published generated Yul (3,656,477, wrapped) | **-12.02%** | 44,033 B (3) |
| [Ziren STARK](benchmarks/ziren/README.md) | ZK (STARK) | **9,482,853** | OPSuccinct Solidity (10,580,055 raw · 13.6× smaller deploy) | **-10.37%** | 48,690 B (3) |
| [Lighter PLONK](benchmarks/zklighter/README.md) | ZK (PLONK) | **354,160** | Lighter Solidity (357,074 · 95.2% precompile-bound) | **-0.82%** | 10,281 B |
| [Curve StableSwap-NG](benchmarks/curve-stableswap/README.md) | DeFi | **35,626** | `solc 0.8.30 --via-ir` (74,150 across 13 fixtures) | **-52.0%** | 2,272 B |
| [Broadcaster](benchmarks/broadcaster/README.md) | Storage Proof | **191,850** | Open Intents Solidity (796,502, mainnet slot 2) | **-75.9% (4.15×)** | 3,638 B |
| [Nitro P-384](benchmarks/nitro-p384/README.md) | ECDSA | **12,859,968** | Base Solidity hinted (24,749,459, 5 sigs) · hintless Jacobian: 23,692,207 (-98.15% calldata) | **-48.04%** | 4,796 B / 7,562 B |

Beside these, a stateful [ERC-20](benchmarks/erc20/README.md) with the behaviour
of OpenZeppelin's takes 12,111 gas for a transfer to a holder, where
OpenZeppelin takes 12,552, Solmate 12,479 and Solady 12,409, in a runtime of
1,292 B against 1,791 B, 2,746 B and 2,032 B. Its README has every method, the
two that lose among them.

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

`tarn init` of a release binary takes the library at the commit of that release,
and with `--local` a `tarn` built from source takes it from its checkout.

For a contract with storage and events, start with `tarn init --tx mycounter` and
the [stateful tutorial](docs/user-guide.md#tutorial-your-first-stateful-contract).
It came after `v0.1.0-beta.1`, so build `tarn` from source.

See the [Quickstart](https://sm-stack.github.io/tarn/getting-started/quickstart)
and [User Guide](docs/user-guide.md) for `Tarn.Spec` proofs, `[[profile]]` PGO,
and on-chain `tarn audit deployed.hex`.

## Verification, Scope & Limits

- **Translation validation**: an untrusted Rust optimizer searches layouts and
  emits a witness; a sound checker in Lean (`formal/Tarn/Check.lean`) verifies
  the chosen bytes inside Lean's kernel. `tarn audit` checks 29 SHA-256 pins including the
  [Surface library and macros](CLAUDE.md#trust-boundary) audited once per
  version, checks `[propext, Quot.sound]`, and replays with
  `leanchecker --fresh` (plus optional
  `--checker both` dual-kernel replay with `leap-kernel`).
  [What a proof rests on](docs/tcb-guide.md) says which files to read, in order.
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
| [benchmarks/](benchmarks/README.md) | 11 verified stateless benchmarks and a stateful ERC-20, with fixtures and reproduction scripts |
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
