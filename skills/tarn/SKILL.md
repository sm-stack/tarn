---
name: tarn
description: Write, compile, verify, audit, and prove functional specs for EVM smart contracts in Lean 4 using Tarn, stateless (`Pure`, `Tarn.Prelude`, `Tarn.Spec`) and stateful (`Tx`, `storage!`, events, external calls, `Tarn.Tx.Std`, `Tarn.Tx.Claims`, `tx_spec`), with `Tarn.toml`, Foundry `forge test` and the `tarn` CLI. Use whenever a task involves authoring or reviewing Tarn contracts, optimizing EVM gas via Tarn layouts, diagnosing `tarn` build/verify/audit issues, or proving contract specifications.
---

# Tarn: Verified Lean 4 to EVM Compiler

Tarn compiles imperative Lean 4 (`tarn_do`) into gas-optimized EVM bytecode
and proves functional equivalence (`∀ cd own, Tarn.EVM.Runs cd own Verified.code (Tarn.EVM.ended own (Tarn.Outcome.of (entry cd.toCall)))`)
inside Lean 4's kernel via translation validation. Compiled bytecode theorems
depend strictly on `[propext, Quot.sound]` (zero `sorry`, zero `native_decide`,
zero `solc` in the trust chain).

## Pick the Kind of Project First

| | Stateless | Stateful |
|---|---|---|
| For | Math, verifiers, parsers: a function of the calldata | Storage, events, `msg.sender`, constructors, external calls |
| Create | `tarn init <dir>` | `tarn init --tx <dir> --local`, with a `tarn` built from source (after `v0.1.0-beta.1`) |
| Source | `src/Main.lean`, `import Tarn.Prelude`, `open Tarn.Surface` | `formal/Main.lean`, `import Tarn.Tx.Dispatch`, `open Tarn hiding dispatch`, `open Tarn.Tx` |
| Method | `@[external] def f .. : Pure α := tarn_do` | `@[external "f(uint256)(uint256)"] def f .. : Tx α := tarn_do`, listed in `tx_dispatch dispatch [f, ..]` |
| Tests | `[[test]]` in `Tarn.toml`, then Foundry | Foundry alone, run by `tarn test` |
| Spec | `src/Spec.lean` with `Tarn.Spec` and `vcgen` | `formal/Spec.lean` with `Tarn.Tx.Claims` and `tx_spec` |
| Output | `.tarn/out/` | `out/` |

For a stateful task read `references/stateful-contracts.md` before you write code.
What follows holds for both kinds unless it says otherwise.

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

A stateless project commits only `Tarn.toml` and `src/` (everything under `.tarn/` is generated). `tarn init --tx` writes the `.gitignore` of a stateful one.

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
tarn audit --claim Spec.my_theorem   # what a theorem assumes, the pinned text of the claims it uses, each definition
                    # it reaches and its axioms, fails on others (--strict-axioms refuses Classical.choice too;
                    # repeat --claim for several theorems: one build for all of them;
                    # these forms replay no proof)
tarn audit          # checks the library's pins, scans the sources, compares bytes, replays with leanchecker --fresh
                    # (--checker leap|both adds leap-kernel; pass deployed.hex to check on-chain code)
tarn deploy         # CREATE2 deployment script in Forge, a simulation without --rpc-url and --broadcast
forge test -vv      # run full Solidity/Foundry unit, differential, and fuzz tests
                    # (kind = "tx": tarn test runs forge test and names the Lean line of a revert)
```

- While iterating use `tarn build --fast` (small search, no proof) or `--no-verify` (whole search, no proof). `tarn build --proof-only` proves the bytes already built and never picks others. `tarn build` takes the cheapest layout that has a proof, so its bytes can differ from those of `--no-verify`.
- Beside the runtime a build writes `.tarn/out/<name>.export.json` (the frames and form it took) and `<name>.costs.json` (gas of each case and bytes under each plan it compared, and why another set of frames was dropped). Read them, never edit them.
- `--allow-oversize` (`build` and `test` only) lets a runtime pass 24,576 B to measure it. `tarn audit` and `tarn deploy` refuse such code: never propose it for a release.
- Bound laptop resources:
  `export LEAN_NUM_THREADS=2 CHECK_JOBS=2 CARGO_BUILD_JOBS=2 RAYON_NUM_THREADS=2`
- Both `tarn` and `evmrun` exit `2` on unknown subcommands or invalid CLI usage.

## Idiomatic Tarn Checklist

Go through it before you call a contract done. [Idiomatic Tarn](https://github.com/sm-stack/tarn/blob/main/docs/idiomatic-tarn.md) has the reasons and a whole contract.

| Do | Don't |
|---|---|
| Put math and validation in small helpers that touch no storage. Say which way a division rounds | Compute in the middle of reads, writes and calls |
| Give a helper the least type: plain function, `View`, `Query`, then `Tx` | Make every helper a `Tx`, or call a stateless `Pure` helper from a `Tx` (it does not typecheck) |
| `Ownable.only`, `ReentrancyGuard.guarded`, `SafeERC20.transfer` of `Tarn.Tx.Std` | Hand-write owner checks, locks and token calls |
| Checks, then writes and events, then external calls | Write storage after a call, or drop the answer of one |
| `storage!` and `struct!`, fields used together in one slot, one handle for several fields | Mask and shift slots by hand |
| `interface!` for calls, `error!` for reverts | Selectors as numbers, reverts with no data |
| `let x ← step`, and `let _ ← step` to drop a result on purpose | `let x := step`, which never runs the step |
| Write plain source and let Tarn choose the layout | Repeat, reorder or split code for gas. A gas difference between equal orders is a compiler defect to report |
| Set `[weights]`, `opt`, `max_regress` or `[[profile]]` only after measuring | Start with knobs |
| Pair `Succeeds` with every `OnSuccess`, and end at a theorem about `Verified.code` | Stop at claims that hold of a method that always reverts |

### Lean that compiles and Lean that does not

- **Use**: `U256`, `I8` to `I256`, `Address`, `Bool`, `Bytes32`, calldata arrays, `if`, `for i in [0:n]` with `break`, ordinary helper definitions, a `structure` around a word. Stateful also `CallBytes`, `Mapping K V`, `Vector T n`, `Core.req`.
- **Refused in both kinds**: `Nat` arithmetic on `.val`, `Int`, recursive helpers (over a `List` too), `while`, `try`, `return` inside a loop, `match` on an `Option` that a test chose, `IO`, `StateM`.
- **Refused in a `Tx` only**: a helper over a type class of your own. **In a `Pure` only**: a helper polymorphic in its monad.
- `set_option tarn.unroll 4` at the top of `src/Main.lean` takes four turns of a loop at a time in a **`Pure`** project, for counts that the call gives. Short runs cost more: measure first.
- `Nat` is for loop indices, constants and Specs. A `for` may run to a word of the calldata or of storage, but no theorem speaks of gas: bound it.
- `tarn audit` refuses `sorry`, `native_decide`, `axiom` and an instance over the library's types alone (another `+` of `U256`).

## Writing Stateless Contracts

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
- For contracts exceeding 24,576 B (EIP-170), set `[build] split = "auto"` and mark cold stages `@[internal]`. A stateful project needs no key: the build shares repeated code until it fits and, if that is not enough, moves methods into facets behind a router.

## Do Not

- **Never** weaken a contract spec to `OnSuccess` or `Refines` just to make a proof pass when valid inputs must succeed (`OnSuccess`, `Refines`, `Tx.OnSuccess` and `Tx.Keeps` hold vacuously for a function that always reverts; use `Succeeds`, `RefinesTotal` or `Tx.Succeeds`).
- **Never** add artificial calldata preconditions to a theorem just to force a proof through, nor hide an assumption about another contract: `Reentered`, `Locked` and `Preserves` belong in the statement and in your report.
- **Never** report a lemma about a Lean function as a result about bytecode. The line `machine` of `tarn audit --claim` says which it is.
- **Never** use `unchecked do`, `open scoped Tarn.Surface.Unchecked`, or `CallArray.getUnchecked` merely to silence a checked-arithmetic or bounds panic without proving the bound.
- **Never** hand-edit generated files: `.tarn/`, `out/`, and in `formal/` `Witness*`, `Creation.lean` and `Bundled*`.
- **Never** add `sorry`, `axiom`, `native_decide`, or `Classical.choice` to compilation proofs, and never casually edit the pinned core files (`formal/Tarn/{Lang,Plain,Tx/Tree,Machine,Core,Check}.lean`).

## Current Scope & Trust Boundary

- **Stateful projects** came after `v0.1.0-beta.1`, so build `tarn` from source for them. `tarn audit --ethlib` (`--fork osaka|glamsterdam`, `--invariant <Module.theorem>`) carries their theorem to frames of Ethereum's EthLib, and refuses a contract that was split into facets. Hegota EIP-8141 Frame transactions are on the roadmap.
- **Gasless model**: `Machine.lean` omits gas accounting, physical memory limits, and the 1,024-word stack limit; hashes and precompiles are abstract `Chain` parameters verified against revm/Forge.

## Worked Examples

In [benchmarks](https://github.com/sm-stack/tarn/tree/main/benchmarks), each README with its measured gas, sizes and what is not proved:
- One contract: `curve-stableswap` (checked AMM math), `falcon512` (packed calldata), `broadcaster` (RLP and trie proofs).
- Over EIP-170: `airbender` (Main and one satellite, 43,443 B) and `ziren` (Main and two).
- Stateful: `erc20`, `morpho-blue` (callbacks and a Spec with invariants), `safe` (Safe v1.4.1: signatures, modules, delegatecall, no Spec) and `seaport` (the basic orders of Seaport 1.6: raw calldata, conduits, zones, a Spec about the storage).
- Libraries: `uniswap-v3` (the math of a pool, with an exactness proof of `mulDiv`) and `solady` (fixed-point math, bits, Merkle proofs, dates, ECDSA, hashes, sorting and Base64, each with a Spec, and in `STATEFUL.md` six contracts with storage: `Ownable`, `OwnableRoles`, `ERC20`, `WETH`, `ERC721`, `ERC4626`).
- For your own stateful contract start with [examples/vault](https://github.com/sm-stack/tarn/tree/main/examples/vault), a vault for an ERC-20 token with its Spec and Foundry tests.

## Deeper References

Load these files only when needed:
- `references/stateful-contracts.md`: `storage!`, `struct!`, `event!`, `error!`, `interface!`, `Tarn.Tx.Std`, constructors, facets, and Specs with `Tarn.Tx.Claims`, `tx_spec` and the lift to bytecode.
- `references/tarn-do-and-abi.md`: exact surface types, `CallArray`, strict ABI rules, `packedLayout!`, `Cursor`, `buffer!`, `table!`, precompiles.
- `references/verification-and-spec.md`: `Tarn.Spec` predicates & bytecode lifts, `vcgen` loop proofs, `leanSPHINCS-160` bridge pattern, Foundry tests, and live `tarn audit`.
