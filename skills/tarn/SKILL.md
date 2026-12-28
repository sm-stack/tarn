---
name: tarn
description: Write, compile, verify, audit, and prove functional specs for EVM smart contracts in Lean 4 using Tarn, mainly stateless ones (`tarn_do`, `Tarn.Prelude`, `Tarn.Spec`, `Tarn.toml`, `tarn test`, Foundry `forge test`, and the `tarn` CLI). Use whenever a task involves authoring Tarn contracts, optimizing EVM gas via Tarn layouts, diagnosing `tarn` build/verify/audit issues, or proving contract specifications with `Tarn.Spec`.
---

# Tarn — Verified Lean 4 to EVM Compiler

Tarn compiles imperative Lean 4 (`tarn_do`) into gas-optimized EVM bytecode
and proves functional equivalence (`∀ cd own, Tarn.EVM.Runs cd own Verified.code (Tarn.EVM.ended own (Tarn.Outcome.of (entry cd.toCall)))`)
inside Lean 4's kernel via translation validation. Compiled bytecode theorems
depend strictly on `[propext, Quot.sound]` (zero `sorry`, zero `native_decide`,
zero `solc` in the trust chain).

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

A Tarn project commits only `Tarn.toml` and `src/` (everything under `.tarn/` is generated).

```sh
tarn init mycontract && cd mycontract  # with a tarn built from source add --local
tarn doctor         # checks elan, Lean 4.36.0, Lake, Cargo, Foundry, Tarn lib
tarn check          # fast elaboration + subset check (no bytecode or proof)
tarn test           # fast build + [[test]] cases in revm (--fuzz N compares against Lean)
                    # a failed case names the error, each file:line:col and loop turn by itself (--trace: every case)
tarn build          # layout search against [[profile]] or [[test]] fixtures, kernel proof + 2 tamper rejections,
                    # then .tarn/out/{<name>.abi.json,I<Name>.sol,<Name>Deploy.sol} for Forge
tarn test --profile # gas per call, opcode class, loop and frame of every contract (--disasm [frame] lists instructions)
tarn audit --summary                 # ABI table, entry, safety notes, axioms (--expanded: the entry as macros left it)
tarn audit --claim Main.my_spec      # what a theorem says (definitions reached) and its axioms, fails on others
                    # (--strict-axioms refuses Classical.choice too; these forms replay no proof)
tarn audit          # checks the library's pins, scans the sources, compares bytes, replays with leanchecker --fresh
                    # (--checker leap|both adds leap-kernel; pass deployed.hex to check on-chain code)
tarn deploy         # CREATE2 deployment script in Forge, a simulation without --rpc-url and --broadcast
forge test -vv      # run full Solidity/Foundry unit, differential, and fuzz tests
                    # (kind = "tx": tarn test runs forge test and names the Lean line of a revert)
```

- While iterating use `tarn build --fast` (small search, no proof) or `--no-verify` (whole search, no proof). `tarn build --proof-only` proves the bytes already built and never picks others. `tarn build` takes the cheapest layout that has a proof, so its bytes can differ from those of `--no-verify`.
- Beside the runtime a build writes `.tarn/out/<name>.export.json` (the frames and form it took) and `<name>.costs.json` (gas of each case and bytes under each plan it compared, and why another set of frames was dropped). Read them, never edit them.
- `verify`, `inspect`, `export`, `ship` and `profile` are no longer commands. Each prints what to run in its place.
- `--allow-oversize` (`build` and `test` only) lets a runtime pass 24,576 B to measure it. `tarn audit` and `tarn deploy` refuse such code: never propose it for a release.
- Bound laptop resources:
  `export LEAN_NUM_THREADS=2 CHECK_JOBS=2 CARGO_BUILD_JOBS=2 RAYON_NUM_THREADS=2`
- Both `tarn` and `evmrun` exit `2` on unknown subcommands or invalid CLI usage.

## Writing Contracts

Import `Tarn.Prelude` and open `Tarn.Surface`:

```lean
import Tarn.Prelude
open Tarn.Surface

@[external]
def add (a b : U256) : Pure U256 := tarn_do
  require! b != 0, stringPayload "zero increment"
  let sum ← a + b
  return sum
```

### Key Rules
- **Two public function attributes**
  - `@[external]` (or `@[external "sig(...)"]`): Solidity ABI method. Omit `entry` in `Tarn.toml` to auto-generate multi-method `contract.entry`.
  - `@[internal]`: keeps a helper as a shared frame (and satellite split candidate).
- Write pure arithmetic helpers as ordinary Lean definitions. Tarn checks their dependencies and inlines them automatically.
- **Bindings & control flow**:
  - `let x ← expr` sequences a `Pure`/`May` action (including checked `+`, `-`, `*`, `/`, `%`, `xs[i]` for memory, `xs.get i` for calldata).
  - `let x := expr` binds a pure value (`let mut` for loop state).
  - Keep the right-hand operand of `&&` and `||` pure; guard right-hand actions with an explicit `if`. Use `let y ← Checked.Arithmetic.sub 0 x` for checked negation.
  - Inside `unchecked do`, use `let y := x + z` for wrapping arithmetic. Checked code rejects `xs[i]!` and implicit reads.
  - Bounded `for i in [lo:hi] do ...` loops with `break`; `while`, `try`, and memory array aliasing are rejected.
  - `return` is only allowed in tail position outside loops.
  - Only `let some x ← ... | revert! ...` supports a `|` fallback.
- **Numeric types & arithmetic**:
  - Real surface numeric types: `U256`, `Surface.Word`, `I128`, `I256`, `IntN bits` (signed lane, multiple of 8), `Address`, `Bool`, `Bytes32`, `BytesN n`, `Fp p`.
  - `U256` and `IntN bits` are **checked by default**: overflow/underflow (including `-MIN`, `MIN / -1`) reverts with `Panic(0x11)`, div/mod by zero with `Panic(0x12)`, and array out-of-bounds with `Panic(0x32)`.
  - `CallArray.get` returns checked `Pure β` (`Panic(0x32)` on `i ≥ xs.len`); `CallArray.getUnchecked` requires `[CallCtx]` via `Pure.withCall` and skips bounds checking.
  - Wrapping arithmetic is available via `Surface.Word` (wrapping by default), `unchecked do ...`, `open scoped Tarn.Surface.Unchecked`, or explicit `Tarn.wadd`/`wsub`/`wmul`/`wdiv`/`wmod`.
- **Strict ABI decoder (stricter than `solc`)**: rejects nonzero `msg.value`, unknown selectors, non-canonical `Address`/`Bool`/`IntN`, `Fp p ≥ p`, unaligned dynamic offsets, and unpadded dynamic `bytes` tails.

## `Tarn.toml` & Testing Conventions

Place all top-level keys (`name`, `entry`, `optimizer_runs`, `tarn_path` or
`tarn_git`+`tarn_rev`, `theorems`, `proof_split_segments`)
**above** the first `[build]`, `[[test]]`, or `[[profile]]` table.

- **Built-in revm tests (`[[test]]`)**: `tarn init` writes starter `[[test]]` cases (`fn`, `args`, `returns`, `revert`, or `calldata_file`) run by `tarn test` and `tarn test --fuzz N`.
- **Profile-guided optimization (`[[profile]]`)**: use `[[profile]]` with `calldata_file = "fixtures/....bin"` (and optional `weight`) to drive `tarn build` layout selection and `tarn test --profile`. Without it a build ranks by `[[test]]`. Releases up to `v0.1.0-beta.1` call the table `[[bench]]`.
- **Foundry tests**: run `tarn build` (writes `.tarn/out/I<Name>.sol` and `.tarn/out/<Name>Deploy.sol`) and test with `forge test` for full unit, differential, and fuzz suites.
- **Frames**: start without `frames`. `tarn build` then also tries the helpers it discovers and takes them only with a proof and where no case gets dearer, so give each method a case. An explicit `frames` list, `[]` too, turns that off: write one where no layout is found or measurements favour it. The optimizer expands a frame at a call where that is cheaper; no key turns that off, and a manifest that still has `inline` is refused: remove the line.
- For contracts exceeding 24,576 B (EIP-170), set `[build] split = "auto"` and mark cold stages `@[internal]`.

## Do Not

- **Never** weaken a contract spec to `OnSuccess` or `Refines` just to make a proof pass when valid inputs must succeed (`OnSuccess` and `Refines` hold vacuously for a function that always reverts; use `Succeeds` or `RefinesTotal`).
- **Never** add artificial calldata preconditions to a theorem just to force a proof through.
- **Never** use `unchecked do`, `open scoped Tarn.Surface.Unchecked`, or `CallArray.getUnchecked` merely to silence a checked-arithmetic or bounds panic without proving the bound.
- **Never** hand-edit generated files under `.tarn/`.
- **Never** add `sorry`, `axiom`, `native_decide`, or `Classical.choice` to compilation proofs, and never casually edit the pinned core files (`formal/Tarn/{Lang,Plain,Tx/Tree,Machine,Core,Check}.lean`).

## Current Scope & Trust Boundary

- **Two kinds of project**: this skill covers stateless `Pure` ones. For storage, events, `msg.sender` or external calls create a stateful one with `tarn init --tx <dir> --local` (after `v0.1.0-beta.1`, so build `tarn` from source) and follow the [stateful tutorial](https://github.com/sm-stack/tarn/blob/main/docs/user-guide.md#tutorial-your-first-stateful-contract). `storage!` declares fields, mappings and fixed arrays (`Vector U256 8`, read and written with `.get i` and `.set i x`, `Panic(0x32)` past the end), `struct!` a mapping's value, `event!` a log, `error!` a custom error and `interface!` the methods of a contract that you call. `import Tarn.Tx.Std` has `Ownable`, `ReentrancyGuard` and `SafeERC20` as plain functions over your own fields, and `tarn audit --expanded [name]` prints what the macros defined. `tarn audit --ethlib` (`--fork osaka|glamsterdam`, `--invariant <Module.theorem>`) carries the theorem to frames of Ethereum's EthLib. Hegota EIP-8141 Frame transactions are on the roadmap.
- **Gasless model**: `Machine.lean` omits gas accounting, physical memory limits, and the 1,024-word stack limit; hashes and precompiles are abstract `Chain` parameters verified against revm/Forge.

## Worked Examples

In [benchmarks](https://github.com/sm-stack/tarn/tree/main/benchmarks), each README with its measured gas, sizes and what is not proved:
- One contract: `curve-stableswap` (checked AMM math), `falcon512` (packed calldata), `broadcaster` (RLP and trie proofs).
- Over EIP-170: `airbender` (Main and one satellite, 43,443 B) and `ziren` (Main and two).
- Stateful: `erc20`, `morpho-blue` (callbacks and a Spec with invariants) and `safe` (Safe v1.4.1: signatures, modules, delegatecall, no Spec).

## Deeper References

Load these files only when needed:
- `references/tarn-do-and-abi.md`: exact surface types, `CallArray`, strict ABI rules, `packedLayout!`, `Cursor`, `buffer!`, `table!`, precompiles.
- `references/verification-and-spec.md`: `Tarn.Spec` predicates & bytecode lifts, `vcgen` loop proofs, `leanSPHINCS-160` bridge pattern, Foundry tests, and live `tarn audit`.
