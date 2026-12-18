---
name: tarn
description: Write, compile, verify, audit, and prove functional specs for stateless EVM smart contracts in Lean 4 using Tarn (`tarn_do`, `Tarn.Prelude`, `Tarn.Spec`, `Tarn.toml`, and the `tarn` CLI). Use whenever a task involves authoring Tarn contracts, fixing `tarn` build/verify/audit issues, optimizing EVM gas via Tarn layouts, or proving properties with `Tarn.Spec`.
---

# Tarn — Verified Lean 4 to EVM Compiler

Tarn compiles Lean 4 functions into gas-optimized EVM bytecode and proves
functional equivalence (`∀ cd, Tarn.Runs cd Verified.code (Tarn.Outcome.of (entry cd))`)
inside Lean 4's kernel with **translation validation** and axioms strictly
restricted to `[propext, Quot.sound]` (zero `sorry`, zero `native_decide`,
zero `solc` in the TCB).

## 1. Project Layout & Quickstart

A Tarn project consists of only two committed paths: `Tarn.toml` and `src/`
(everything under `.tarn/` is generated).

```sh
tarn init mycontract && cd mycontract
tarn doctor       # checks elan, Lean 4.36.0, Lake, Cargo, optional Foundry, Tarn lib
tarn check        # fast elaboration + subset check (no bytecode/proof)
tarn test         # fast build + [[test]] cases in revm (--fuzz N for differential fuzzing)
tarn build        # profile-guided layout search -> .tarn/out/<name>.hex + .abi.json
tarn inspect      # prints ABI, expanded Core entry (--expanded), axioms, safety notes
tarn verify       # checks existing .tarn/out/<name>.hex + 2 tamper rejections
tarn audit        # compares bytes, checks axioms, replays with leanchecker --fresh
tarn ship         # runs check -> test -> build -> inspect -> verify -> audit in order
```

- Unknown `tarn` (and `evmrun`) subcommands exit with code `2`.
- Use `--fast` while iterating (`tarn build --fast`, `tarn ship --fast`).
- Bound laptop resources with:
  `export LEAN_NUM_THREADS=2 CHECK_JOBS=2 CARGO_BUILD_JOBS=2 RAYON_NUM_THREADS=2`

## 2. Writing Contracts (`Tarn.Prelude` & `tarn_do`)

Always import `Tarn.Prelude` and open `Tarn.Surface`:

```lean
import Tarn.Prelude
open Tarn.Surface

@[external]
def add (a b : U256) : View U256 := tarn_do
  require! b != 0, stringPayload "zero increment"
  let sum ← a + b
  return sum
```

### Function Attributes (only 3 public attributes)
- `@[external]` — exposes a Solidity ABI method; omit `entry` in `Tarn.toml` to auto-generate a multi-method dispatcher `contract.entry`. Optionally specify an explicit wire signature: `@[external "add(uint256 a, uint256 b)(uint256 result)"]`.
- `@[internal]` — preserves a helper as a reusable frame across call sites (and a satellite split candidate for large contracts).
- `@[pure]` — marks a small pure arithmetic helper for `tarn_do` expansion and dependency checking.

### `tarn_do` Semantics & Rules
- `let x ← expr` binds a `View`/`May` action (including checked `+`, `-`, `*`, `/`, `%`, unary `-` on `IntN`, `xs.get i`). Every `←` action is sequenced; unsupported action forms fail closed.
- `let x := expr` binds a pure expression (`let mut` for loop-carried state).
- `require! cond` / `require! cond, payload` / `revert! payload` / `revertString! "msg"` / `evmPanic! 0x11` for reverts.
- `for i in [lo:hi] do ...` for bounded loops (`break` is supported; `while` and `try` are rejected; `return` must be in tail position outside loops).
- Only `let some x ← ... | revert! ...` supports a `|` fallback (tuple patterns with `| revert!` are rejected).

### Checked Arithmetic & Numeric Types
- Types: `U256`, `U8`..`U128`, `I8`..`I256` (`IntN bits`), `Address`, `Bool`, `Bytes32`, `BytesN n`, `Fp p`.
- Default arithmetic on `U256` and `IntN bits` is **checked**: overflow/underflow (including signed `-MIN` and `MIN / -1`) reverts with `Panic(0x11)`; division/mod by zero reverts with `Panic(0x12)`.
- Opt into wrapping arithmetic only with `unchecked do ...` (which opens `scoped Tarn.Surface.Unchecked`) or explicit `Tarn.wadd`, `Tarn.wsub`, `Tarn.wmul`, `Tarn.wdiv`, `Tarn.wmod`.
- Memory arrays (`Array.replicate`, `a[i]!`, `a[i] := x`): bounds-checked inside `tarn_do` (`Panic(0x32)`). No aliasing of memory arrays.

### Calldata Arrays (`CallArray`) & Strict ABI Decoder
- `CallArray.get` returns a checked `View β` and reverts with `Panic(0x32)` if `i ≥ xs.len`:
  ```lean
  def readAt (xs : CallArray U256) (i : Nat) : View U256 := tarn_do
    let x ← xs.get i
    return x
  ```
- `CallArray.getUnchecked` requires `[CallCtx]` (via `View.withCall`) and skips the bounds check; use ONLY when `i < xs.len` is already established.
- **Strict ABI decoder (stricter than `solc`)**:
  - Rejects nonzero `msg.value`, unknown selectors, truncated heads, non-canonical `Address`/`Bool`/`IntN`, and `Fp p` values `≥ p`.
  - Requires every dynamic offset to be a multiple of 32 beyond the head (relative to its enclosing ABI base).
  - Requires dynamic `bytes` tails to include full 32-byte trailing word padding (e.g., 5 bytes of payload need 27 trailing padding bytes).

### Packed Layouts, Buffers, Tables, Precompiles
- `packedLayout! Name [...] exact` and `Cursor.*` for zero-overhead packed binary wire formats (ZK/PQC verifiers).
- `buffer! State [field : width, ...]` for named flat scratch space.
- `table! name : Array Nat := ...` for compile-time constant tables with kernel-checked value bounds (`external_rom = true` moves tables to an `EXTCODECOPY` ROM contract).
- `import Tarn.Precompiles` + `[ChainCtx]` for 18 typed precompiles (`0x01`–`0x11`, `0x100`). Failure (`status == 0`) reverts by default; `Precompiles.tryWord` opts into local fallback (beware EIP-150 63/64 gas forwarding!).

## 3. Proving Functional Specs with `Tarn.Spec`

Keep specification proofs in a separate file from the contract so generated bytecode proofs stay on `[propext, Quot.sound]`:

```lean
import Tarn.Spec
open Tarn Tarn.Surface Tarn.Spec Std.WP
set_option experimental.vcgen true
```

- **Five spec predicates**:
  - `OnSuccess P x Q` — partial correctness (reverts allowed)
  - `Succeeds P x Q` — total correctness (must return and satisfy `Q`; `Succeeds.onSuccess` weakens to `OnSuccess`)
  - `Refines P x spec` / `RefinesTotal P x spec` — agreement with a pure reference function
  - `RevertsWhen P x (E := fun _ => True)` — mandatory revert (optionally constraining exact revert bytes)
- **Three EVM bytecode lifts** (for `bytecode : ∀ cd, Runs cd code (Outcome.of (entry cd))`):
  - `h.runs bytecode` (`Succeeds` → `∃ res, Returns cd code res ∧ Q res cd`)
  - `h.returns bytecode` (`OnSuccess` → `∀ res, Returns cd code res → Q res cd`)
  - `h.runs bytecode` (`RevertsWhen` → `∃ e, Runs cd code (.reverts e) ∧ E e`)
- Add `theorems = ["my_spec"]` at the top of `Tarn.toml` (above any `[build]` / `[[test]]` table) to check and report custom theorems during `tarn ship` and `tarn audit`.
- `Tarn.Spec` proofs depend on `[propext, Classical.choice, Quot.sound]` (via `Std.WP`). `Verified.bytecode` remains `[propext, Quot.sound]`.

## 4. `Tarn.toml` Essentials

Always place top-level keys (`name`, `entry`, `optimizer_runs`, `tarn_path` or `tarn_git`+`tarn_rev`, `theorems`, `bounded_layout`, `proof_split_segments`) **above** the first `[build]`, `[[test]]`, or `[[bench]]` table.
- Large contracts (> 24,576 B EIP-170): set `[build] split = "auto"` and mark cold stages `@[internal]` (each satellite gets its own proof; Main's theorem pins satellite code).
- Live audits: `cast code "$ADDR" --rpc-url "$RPC" > deployed.hex && tarn audit deployed.hex` (and audit every satellite / external ROM at the same block).

## 5. Current Limits (Stateless `View` Subset)

- **Not supported yet**: contract storage (`SLOAD`/`SSTORE`), transient storage, events (`LOG*`), `msg.sender`, state-modifying external `CALL`. Keep state and access control in a calling contract.
- **Model boundaries**: `Evm.lean` is gasless (gas sufficiency, physical memory bounds, and the 1,024 EVM stack limit are outside `Verified.bytecode`); hashes and precompiles are abstract `Chain` parameters tested against revm.
- **Core TCB**: Never modify `formal/Tarn/{Lang,Plain,Evm,Core,Check}.lean` casually—`tarn audit` pins their SHA-256 digests.
