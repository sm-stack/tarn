---
name: tarn
description: Write, compile, verify, audit, and prove functional specs for EVM smart contracts in Lean 4 using Tarn, using `import Tarn`, `contract`, `Pure`, `View`, `Tx`, `storage!`, events, external calls and `tarn_spec`, with `Tarn.toml`, Foundry `forge test` and the `tarn` CLI. Use whenever a task involves authoring or reviewing Tarn contracts, optimizing EVM gas via Tarn layouts, diagnosing `tarn` build/verify/audit issues, or proving contract specifications.
---

# Tarn: Verified Lean 4 to EVM Compiler

Tarn compiles imperative Lean 4 (`tarn_do`) into gas-optimized EVM bytecode
and proves functional equivalence (`∀ cd own, Tarn.EVM.Runs cd own Verified.code (Tarn.EVM.ended own (Tarn.Outcome.of (entry cd.toCall)))`)
inside Lean 4's kernel via translation validation. Compiled bytecode theorems
depend strictly on `[propext, Quot.sound]` (zero `sorry`, zero `native_decide`,
zero `solc` in the trust chain).

## Start with the methods

Use `tarn init <dir> --local` with a source build. Edit `src/Main.lean`.
Write `import Tarn` and `open Tarn.Surface`. The method result specifies which
operations are available. A `Pure` computation reads calldata, a `View` can
also read storage and a `Tx` can change state and interact with other accounts.
The grades lift in that order. List public methods in `contract dispatch [f, g]`
and set `entry = "dispatch"` in `Tarn.toml`. For storage and calls, read
`references/stateful-contracts.md`. Put claims in `src/Spec.lean`, import
`Main` and `Tarn.Tx.Spec.Auto`, and prove them with `tarn_spec`.

## Installation

If `tarn` is not on `PATH`:
- Download a prebuilt release tarball from `https://github.com/sm-stack/tarn/releases` (Linux x86_64/aarch64, macOS Apple Silicon) and put `tarn` on `PATH`, **or** build from source:
  ```sh
  git clone https://github.com/sm-stack/tarn && cd tarn
  cargo build --release -p tarn-lang
  export PATH="$PWD/target/release:$PATH"
  ```
- Install [elan](https://github.com/leanprover/elan) (auto-fetches pinned Lean 4.36.0) and optional [Foundry](https://getfoundry.sh/) (`forge`, `cast`).
- Run `tarn doctor` to verify tools and library resolution.

## Quick Workflow

Commit the Lake package in `src/` alongside `Tarn.toml` and any Foundry tests.

```sh
tarn init mycontract && cd mycontract  # add --local when using a tarn built from source
tarn doctor         # verify elan, Lean 4.36.0, Lake, Cargo, Foundry, and Tarn library
tarn check          # fast elaboration + subset check (no bytecode or proof)
tarn test           # runs [[test]] cases in revm (--fuzz N diffs vs Lean; --trace shows reverts/frames)
                    # or rebuilds if changed + runs forge test (--fast skips full search; -- passes flags to forge)
tarn build          # layout search, kernel proof + tamper rejections, then ABI and Solidity exports
tarn test -- --gas-report            # Foundry per-method gas report (use evmrun prof for per-opcode/loop profiling)
tarn audit --summary                 # ABI routing table, selectors, entry, safety notes, axioms (--expanded shows macro output)
tarn audit --claim Spec.count_value   # premises, pins selected by the statement closure, and proof axioms
                    # (--strict-axioms also rejects Classical.choice; repeat --claim to check multiple theorems in one build;
                    # does not replay proofs)
tarn audit          # verify all 105 library pins, scan sources, match bytes, replay with leanchecker --fresh
                    # (pass deployed.hex to verify on-chain bytes; for stateful immutables, verify printed immutable words separately)
tarn deploy         # Forge deployment script (local simulation unless --rpc-url and --broadcast are passed)
forge test -vv      # full Solidity/Foundry unit, differential, and fuzz suites
```

- During iteration, use `tarn build --fast` (small search, no proof) or `--no-verify` (full search, no proof). `tarn build --proof-only` proves the already-built bytes without re-searching. `tarn build` selects the cheapest layout that passes proof verification, so its bytes can differ from `--no-verify`.
- `tarn build` writes deployment artifacts under `out/` (`Witness.hex`, `Witness.packed` for packed ROMs, `Creation.hex`, `I<Name>.sol`, `<Name>Deploy.sol`, and `bundle.json` for facet-split contracts). Proof sharding (`Tx/Obligation.lean`) and cached native `TxExport` run automatically with zero manifest knobs and zero TCB impact.
- `--allow-oversize` (`build` and `test` only) permits runtimes exceeding 24,576 B for measurement. `tarn audit` and `tarn deploy` reject oversized code: never ship it.
- Bound laptop resources:
  `export LEAN_NUM_THREADS=2 CHECK_JOBS=2 CARGO_BUILD_JOBS=2 RAYON_NUM_THREADS=2`
- Both `tarn` and `evmrun` exit `2` on unknown subcommands or invalid CLI usage.

## Idiomatic Tarn Checklist

Verify every item before considering a contract finished. See [Idiomatic Tarn](https://github.com/sm-stack/tarn/blob/main/docs/idiomatic-tarn.md) for the full worked example.

| Do | Don't |
|---|---|
| Put math and validation in small pure helpers; document rounding direction | Interleave complex math with storage reads, writes, and external calls |
| Give each helper the narrowest grade it needs. Lean lifts `Pure` to `View` and `View` to `Tx` | Make every helper a `Tx` |
| Use `Ownable.only`, `ReentrancyGuard.guarded`, `SafeERC20.transfer` from `Tarn.Tx.Std` | Hand-write owner checks, reentrancy locks, or raw ERC-20 calls |
| Follow checks, then storage effects and events, then external calls | Update storage after an external call, or ignore a call's return value |
| Use `storage!` and `struct!`; pack co-accessed fields in one slot; reuse `.at` handles | Shift and mask storage slots manually |
| Declare calls with `interface!` and custom errors with `error!` | Hardcode selectors or revert with empty data |
| Bind every monadic step with `←` (use `let _ ← step` to discard a result) | Use `let x := step` for an action (it will not execute) |
| Write straightforward source and let Tarn select the layout | Reorder, duplicate, or manually split code for gas (report compiler gas defects instead) |
| Tune `[weights]`, `opt`, `max_regress`, or `[[profile]]` only after measuring | Add optimization knobs prematurely |
| Pair `Succeeds` with every `OnSuccess`, and lift specs to `Verified.code` | Stop at partial claims that hold vacuously for reverting functions |

### Supported vs. Rejected Lean Subset

- **Supported**: `U256`, `I8`..`I256`, `Address`, `Bool`, `Bytes32`, calldata arrays, `if`, bounded `for i in [0:n]` with `break`, ordinary helper definitions, wrapper `structure`s around words. Use `CallBytes` for calldata bytes. Storage types include `Mapping K V`, `Vector T n`, `Core.req`, and memory `Array U256` (`Array.replicate n 0` or push-loop with `Checked.get`/`Checked.set`).
- **Rejected**: `Nat` arithmetic on `.val`, `Int`, recursive helpers (including over `List`), `while`, `try`, `return` inside a loop, `match` on a branch-dependent `Option`, `IO`, `StateM`.
- **Rejected in `Tx` only**: helpers over user-defined type classes. **Rejected in `Pure` only**: monad-polymorphic helpers.
- `set_option tarn.unroll 4` (power of two, in `src/Main.lean` only; forbidden in `lakefile.toml`) unrolls dynamic-count `Pure` loops; short loops can regress in gas, so measure on representative calls with `tarn test -- --gas-report` or `evmrun prof`.
- `Nat` is for loop indices, constants, and specs. Always bound caller-controlled loop counts explicitly because the EVM model is gasless.
- `tarn audit` rejects `sorry`, `native_decide`, `axiom`, and local typeclass instances over Tarn library types alone (such as redefining `+` on `U256`).

## Writing Stateless Contracts

Import `Tarn` and open `Tarn.Surface`:

```lean
import Tarn
open Tarn.Surface

def add (a b : U256) : Pure U256 := tarn_do
  require! b != 0, stringPayload "zero increment"
  let sum ← a + b
  return sum

contract [add]
```

### Key Rules
- List each ABI method once in `contract [add]`. Supply an explicit ABI signature after the method name when needed.
- `@[internal]` keeps a helper as a shared frame.

- Pure arithmetic helpers need no attribute; Tarn checks dependencies and inlines them automatically.
- **Bindings & control flow**:
  - `let x ← expr` sequences a `Pure`/`May` action (checked `+`, `-`, `*`, `/`, `%`, `xs[i]` for memory, `xs.get i` for calldata).
  - `let x := expr` binds a pure value (`let mut` for loop state).
  - Keep the right-hand operand of `&&` and `||` pure; guard right-hand actions with `if`. Use `let y ← Checked.Arithmetic.sub 0 x` for checked negation.
  - Inside `unchecked do`, use `let y := x + z` for wrapping arithmetic. Checked code rejects `xs[i]!` and implicit reads.
  - Bounded `for i in [lo:hi] do ...` loops with `break`; `while`, `try`, and memory array aliasing are rejected.
  - `return` is only allowed in tail position outside loops. Only `let some x ← ... | revert! ...` supports a `|` fallback.
- **Numeric types & arithmetic**:
  - Surface numeric types: `U256`, `Surface.Word`, `I128`, `I256`, `IntN bits` (multiple of 8), `Address`, `Bool`, `Bytes32`, `BytesN n`, `Fp p`.
  - `U256` and `IntN bits` are **checked by default**: overflow/underflow (including `-MIN`, `MIN / -1`) reverts with `Panic(0x11)`, div/mod by zero with `Panic(0x12)`, and array out-of-bounds with `Panic(0x32)`.
  - `CallArray.get` returns checked `Pure β` (`Panic(0x32)` on `i ≥ xs.len`); `CallArray.getUnchecked` requires `[CallCtx]` via `Pure.withCall` and skips bounds checking.
  - Wrapping arithmetic: `Surface.Word`, `unchecked do ...`, `open scoped Tarn.Surface.Unchecked`, or `Tarn.wadd`/`wsub`/`wmul`/`wdiv`/`wmod`.
- **Strict ABI decoder (stricter than `solc`)**: rejects nonzero `msg.value`, unknown selectors, non-canonical `Address`/`Bool`/`IntN`, `Fp p ≥ p`, unaligned dynamic offsets, and unpadded dynamic `bytes` tails.

## `Tarn.toml` & Testing Conventions

Place all top-level keys (`name`, `entry`, `constructor`, `immutables`, `opt`, `max_regress`, `fork`, `join_after`, `namespace`, `optimizer_runs`) **above** the first `[weights]`, `[[test]]`, or `[[profile]]` table. `Tarn.toml` rejects unknown keys (there is no `[build]` table and no `frames`, `split`, `external_rom`, `theorems`, or `proof_split_segments` key).

- **Built-in revm tests (`[[test]]`)**: Use `[[test]]` cases (`fn`, `args`, `returns`, `revert`, or `calldata_file`) run by `tarn test` and `tarn test --fuzz N`.
- **Profile-guided optimization (`[[profile]]`)**: use `[[profile]]` with `calldata_file = "fixtures/....bin"` (and optional `weight`) to drive `tarn build` layout selection. Without `[[profile]]`, `tarn build` ranks by `[[test]]` (or `[weights]` for stateful methods).
- **Foundry tests**: run `tarn build` (writes `out/I<Name>.sol` and `out/<Name>Deploy.sol`) and run `tarn test` or `forge test -vv` for full unit, differential, and fuzz suites (`tarn test -- --gas-report` prints per-method gas).
- **Frames & code sharing**: `tarn build` automatically discovers reusable helpers (and respects `@[internal]`), adopting shared frames only with a valid proof and without gas regressions.
- **Oversized contracts (>24,576 B, EIP-170)**: zero manifest keys needed. `tarn build` automatically shares repeated code, runs a fast-path scout for large contracts, and if still oversized either moves methods into `DELEGATECALL` facets behind a router (`out/bundle.json`) or packs constant tables / code pages into `STOP`-prefixed data accounts (`out/Witness.packed`).

## Do Not

- **Never** weaken a spec to `OnSuccess` or `Refines` just to make a proof pass when valid inputs must succeed (`OnSuccess`, `Refines`, `Tx.OnSuccess`, and `Tx.Keeps` hold vacuously for a function that always reverts; use `Succeeds`, `RefinesTotal`, or `Tx.Succeeds`).
- **Never** add artificial calldata preconditions to force a proof through, or hide callee assumptions (`Reentered`, `Locked`, `Preserves` must stay explicit in the statement and your report).
- **Never** report a source-level Lean lemma as a bytecode theorem. Check the `machine` line of `tarn audit --claim` to confirm it reaches `Tarn.EVM.Runs` or `Tarn.EVM.RunsBundle`.
- **Never** use `unchecked do`, `open scoped Tarn.Surface.Unchecked`, or `CallArray.getUnchecked` merely to silence a checked-arithmetic or bounds panic without proving the bound.
- **Never** hand-edit generated files: `out/` and in `src/` `Witness*`, `Creation.lean`, and `Bundled*`.
- **Never** add `sorry`, `axiom`, `native_decide`, or `Classical.choice` to compilation proofs, and never casually edit pinned TCB files (Two-Tier Minimal TCB: 13 Tier 1 core semantics files / 1,863 LOC; 12 Tier 2 optional spec & standard library files / 908 LOC including `Surface/Return.lean` and `Bn254.lean`; 2 Proved integrity files / 1,050 LOC; 78 HashOnly files = 105 pins total).

## Current Scope & Trust Boundary

- **Stateful projects** were added after `v0.1.0-beta.1` (build `tarn` from source). `tarn audit --ethlib` (`--fork osaka|glamsterdam`, `--invariant <Module.theorem>`) lifts stateful bytecode theorems to Ethereum's EthLib frames (does not yet support facet-split contracts). Hegota EIP-8141 Frame transactions are on the roadmap.
- **Gasless model**: `Machine.lean` omits gas accounting, physical memory limits, and the 1,024-word stack limit; hashes and precompiles are abstract `Chain` parameters tested against revm/Forge.

## Worked Examples

In [benchmarks](https://github.com/sm-stack/tarn/tree/main/benchmarks) (each README records measured gas, sizes, and proof limits):
- Single-contract stateless: `curve-stableswap` (checked AMM math), `falcon512` (packed calldata), `broadcaster` (RLP and MPT proofs).
- Multi-contract stateless (>24,576 B): `airbender` (Main + 1 satellite = 43,443 B raw; 44,033 B across 3 contracts with 590 B Solidity adapter) and `ziren` (Main + 2 satellites = 48,690 B raw).
- Stateful contracts: `erc20`, `morpho-blue` (callbacks + invariant Spec), `safe` (Safe v1.4.1: signatures, modules, delegatecall, no Spec), and `seaport` (Seaport 1.6 basic orders: raw calldata, conduits, zones, storage Spec).
- Libraries: `uniswap-v3` (pool math, with `mulDiv` exactness proof) and `solady` (fixed-point math, bits, Merkle proofs, dates, ECDSA, hashes, sorting, Base64, plus six stateful contracts in `STATEFUL.md`: `Ownable`, `OwnableRoles`, `ERC20`, `WETH`, `ERC721`, `ERC4626`).
- Starter stateful example: [examples/vault](https://github.com/sm-stack/tarn/tree/main/examples/vault) (ERC-20 vault with Spec and Foundry tests).

## Deeper References

Load these files only when needed:
- `references/stateful-contracts.md`: `storage!`, `struct!`, `event!`, `error!`, `interface!`, `Tarn.Tx.Std`, memory arrays, constructors, facets, and specs with `Tarn.Tx.Claims`, `tarn_spec`, and bytecode lifts.
- `references/tarn-do-and-abi.md`: exact surface types, `CallArray`, strict ABI rules, `tarn.unroll`, `packedLayout!`, `Cursor`, `buffer!`, `table!`, precompiles.
- `references/verification-and-spec.md`: `Tarn.Tx.Spec.Auto` predicates & bytecode lifts, `tarn_spec` and `vcgen` loop proofs, `leanSPHINCS-160` bridge pattern, Foundry tests, and live `tarn audit`.
