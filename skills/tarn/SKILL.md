---
name: tarn
description: Write, compile, verify, audit, and prove functional specs for stateless EVM smart contracts in Lean 4 using Tarn (`tarn_do`, `Tarn.Prelude`, `Tarn.Spec`, `Tarn.toml`, Foundry `forge test`, and the `tarn` CLI). Use whenever a task involves authoring Tarn contracts, optimizing EVM gas via Tarn layouts, diagnosing `tarn` build/verify/audit issues, or proving contract specifications with `Tarn.Spec`.
---

# Tarn — Verified Lean 4 to EVM Compiler

Tarn compiles imperative Lean 4 (`tarn_do`) into gas-optimized EVM bytecode
and proves functional equivalence (`∀ cd, Tarn.Runs cd Verified.code (Tarn.Outcome.of (entry cd))`)
inside Lean 4's kernel via translation validation. Compiled bytecode theorems
depend strictly on `[propext, Quot.sound]` (zero `sorry`, zero `native_decide`,
zero `solc` in the trust chain).

## Quick Workflow

A Tarn project commits only `Tarn.toml` and `src/` (`.tarn/` is generated).

```sh
tarn init mycontract && cd mycontract
tarn doctor       # checks elan, Lean 4.36.0, Lake, Cargo, Foundry, Tarn lib
tarn check        # fast elaboration + subset check (no bytecode or proof)
tarn build        # profile-guided layout search against [[bench]] fixtures
tarn inspect      # prints ABI, expanded Core entry (--expanded), safety notes, axioms
tarn verify       # checks .tarn/out/<name>.hex + 2 tamper rejections
tarn audit        # compares bytes, verifies axioms, replays with leanchecker --fresh
tarn ship         # runs check -> test -> build -> inspect -> verify -> audit in order
tarn export --sol # writes standalone Solidity deployment wrapper for Foundry
forge test -vv    # run full Solidity/Foundry unit, differential, and fuzz tests
```

- Use `--fast` while iterating (`tarn build --fast`, `tarn ship --fast`).
- Bound laptop resources:
  `export LEAN_NUM_THREADS=2 CHECK_JOBS=2 CARGO_BUILD_JOBS=2 RAYON_NUM_THREADS=2`
- Both `tarn` and `evmrun` exit `2` on unknown subcommands or invalid CLI usage.

## Writing Contracts

Import `Tarn.Prelude` and open `Tarn.Surface`:

```lean
import Tarn.Prelude
open Tarn.Surface

@[external]
def add (a b : U256) : View U256 := tarn_do
  require! b != 0, stringPayload "zero increment"
  let sum ← a + b
  return sum
```

### Key Rules
- **3 public attributes only**:
  - `@[external]` (or `@[external "sig(...)"]`): Solidity ABI method. Omit `entry` in `Tarn.toml` to auto-generate multi-method `contract.entry`.
  - `@[internal]`: keeps a helper as a shared frame (and satellite split candidate).
  - `@[pure]`: marks a small pure helper for `tarn_do` expansion.
- **Bindings & control flow**:
  - `let x ← expr` sequences a `View`/`May` action (including checked `+`, `-`, `*`, `/`, `%`, unary `-` on `IntN`, `xs.get i`).
  - `let x := expr` binds a pure value (`let mut` for loop state).
  - Bounded `for i in [lo:hi] do ...` loops with `break`; `while`, `try`, array aliasing, and non-tail `return` outside loops are rejected.
  - Only `let some x ← ... | revert! ...` supports a `|` fallback.
- **Checked by default**:
  - `U256` and `IntN bits` arithmetic reverts on overflow/underflow (including `-MIN`, `MIN / -1`) with `Panic(0x11)`, div/mod by zero with `Panic(0x12)`, and array out-of-bounds with `Panic(0x32)`.
  - `CallArray.get` returns checked `View β` (`Panic(0x32)` on `i ≥ xs.len`); `CallArray.getUnchecked` requires `[CallCtx]` via `View.withCall` and skips bounds checking.
  - Opt into wrapping math only via `unchecked do ...` or `Tarn.wadd`/`wsub`/`wmul`/`wdiv`/`wmod`.
- **Strict ABI decoder (stricter than `solc`)**: rejects nonzero `msg.value`, unknown selectors, non-canonical `Address`/`Bool`/`IntN`, `Fp p ≥ p`, unaligned dynamic offsets, and unpadded dynamic `bytes` tails.

## `Tarn.toml` & Testing Conventions

Place all top-level keys (`name`, `entry`, `optimizer_runs`, `tarn_path` or
`tarn_git`+`tarn_rev`, `theorems`, `bounded_layout`, `proof_split_segments`)
**above** the first `[build]` or `[[bench]]` table.

- Use `[[bench]]` with `calldata_file = "fixtures/....bin"` to drive profile-guided layout optimization.
- Use `tarn export --sol` + Foundry (`forge test`) for contract test suites, fuzzing, and differential checks against Solidity/Yul baselines.
- For contracts exceeding 24,576 B (EIP-170), set `[build] split = "auto"` and mark cold stages `@[internal]`.

## Current Scope & Trust Boundary

- **Stateless `View` today**: storage (`SLOAD`/`SSTORE`), transient storage, events (`LOG*`), `msg.sender`, and state-modifying external `CALL` stay in the calling contract. (Stateful `Tx`, Glamsterdam, and Hegota EIP-8141 Frame transactions are on the roadmap.)
- **Gasless model**: `Evm.lean` omits gas accounting, physical memory limits, and the 1,024-word stack limit; hashes and precompiles are abstract `Chain` parameters verified against revm/Forge.
- **Core TCB**: Never modify `formal/Tarn/{Lang,Plain,Evm,Core,Check}.lean` casually (`tarn audit` pins all five files).

## Deeper References

Load these files only when needed:
- `references/tarn-do-and-abi.md`: numeric types, `CallArray`, strict ABI rules, `packedLayout!`, `Cursor`, `buffer!`, `table!`, precompiles.
- `references/verification-and-spec.md`: `Tarn.Spec` predicates & bytecode lifts, `vcgen` loop proofs, `leanSPHINCS-160` bridge pattern, Foundry tests, and live `tarn audit`.
