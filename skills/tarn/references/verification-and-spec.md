# Verification, `Tarn.Spec`, Foundry Testing & Auditing

## 1. End-to-End Protocol Proofs (Soundness Bridge Pattern)

Compose `Verified.bytecode` directly with an upstream formal specification (as in `benchmarks/lean-sphincs-160/bridge/Functional.lean`):

```lean
theorem bytecode_returns_one_implies_spec_true (cd : Call) (oracle : Matches cd)
    (ok : Runs cd Verified.code (Outcome.of (.ok [1]))) :
    ValidABI cd ∧ run concrete (Spec.verify (publicKey cd) (payload cd) (signature cd)) = true := by
  have out := (Verified.bytecode cd).unique ok
  ...
```

This chains the compiled EVM runtime directly to upstream cryptographic correctness and unforgeability theorems without modifying the compiler TCB.

## 2. Proving `tarn_do` Contracts with `Tarn.Spec` + `vcgen`

Keep specification proofs in a separate file from the contract so generated `Verified.bytecode` stays on `[propext, Quot.sound]`:

```lean
import Tarn.Spec
open Tarn Tarn.Surface Tarn.Spec Std.WP
set_option experimental.vcgen true
```

### Five predicates
- `OnSuccess P x Q`: partial correctness (if the call returns, `Q` holds; reverts are allowed).
- `Succeeds P x Q`: total correctness (the call must return and satisfy `Q`; `Succeeds.onSuccess` weakens to `OnSuccess`).
- `Refines P x spec`: partial agreement with pure reference function `spec : Call -> α` (reverts allowed).
- `RefinesTotal P x spec`: total agreement with `spec` (must return and equal `spec cd`).
- `RevertsWhen P x (E := fun _ => True)`: mandatory revert with optional payload predicate `E`.

> **Critical pitfall**: `OnSuccess` and `Refines` are vacuously satisfied by a function that **always reverts**. Never switch a spec from `Succeeds`/`RefinesTotal` to `OnSuccess`/`Refines` just to get a proof to pass when valid inputs are required to return.

### Three EVM bytecode lift lemmas
Given `bytecode : ∀ cd, Runs cd code (Outcome.of (entry cd))`:
- `h.runs bytecode` (`Succeeds` -> `∃ res, Returns cd code res ∧ Q res cd`)
- `h.returns bytecode` (`OnSuccess` -> `∀ res, Returns cd code res → Q res cd`)
- `h.runs bytecode` (`RevertsWhen` -> `∃ e, Runs cd code (.reverts e) ∧ E e`)

### Single-shot loop verification
Run `plain_kernel f` once for the definition and rewrite with `rw [f.stdCore]` before loop verification. Supply `vcgen invariants` with a predicate over the loop index, loop state, and call. Early `break` passes its state directly to post-loop `require!` and `return` in one `vcgen` pass (see `formal/Test/NewtonSpecTest.lean`).

Add `theorems = ["my_spec"]` at the top of `Tarn.toml` so `tarn ship` and `tarn audit` check the theorem and report its transitive axioms (`[propext, Classical.choice, Quot.sound]` via `Std.WP`).

## 3. Built-in `tarn test` & Foundry Testing Workflow

`tarn init` writes `[[test]]` cases in `Tarn.toml`:
```toml
[[test]]
name = "two plus three"
fn = "add"
args = [2, 3]
returns = [5]

[[test]]
name = "short call"
fn = "add"
revert = ""
```
Run `tarn test` (or `tarn test --fuzz 128` to differentially fuzz against the Lean evaluator) and `tarn profile` to inspect per-call and per-loop gas.

For production contracts, export the verified runtime and run Foundry (`forge test`):
```sh
tarn build
tarn export --sol   # emits .tarn/out/I<Name>.sol and .tarn/out/<Name>Deploy.sol
forge test -vv
```
Import both generated files in Solidity tests (`import {ISum} from "../.tarn/out/ISum.sol";` and `import {SumDeploy} from "../.tarn/out/SumDeploy.sol";`, then `sum = SumDeploy.deploy();`).

## 4. Auditing Deployed Bytecode

```sh
cast code "$ADDRESS" --rpc-url "$RPC_URL" > deployed.hex
tarn audit deployed.hex
```

- For external ROM builds: `tarn audit deployed.hex deployed.rom.hex`.
- For satellite bundles: fetch and audit Main plus every satellite address at the same block.
- Check EIP-7702 delegation status on pinned addresses.
