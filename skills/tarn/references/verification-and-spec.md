# Verification, `Tarn.Tx.Spec.Auto`, Foundry Testing & Auditing

## 1. End-to-End Protocol Proofs (Soundness Bridge Pattern)

Compose `Verified.stock`, the theorem over a bare `Call` that `Verified.bytecode` comes from, directly with an upstream formal specification (as in `benchmarks/lean-sphincs-160/bridge/Functional.lean`):

```lean
theorem bytecode_returns_one_implies_spec_true (cd : Call) (oracle : Matches cd)
    (ok : Runs cd Verified.code (Outcome.of (.ok [1]))) :
    ValidABI cd ∧ run concrete (Spec.verify (publicKey cd) (payload cd) (signature cd)) = true := by
  have out := (Verified.stock cd).unique ok
  ...
```

This chains the compiled EVM runtime directly to upstream cryptographic correctness and unforgeability theorems without modifying the compiler TCB.

## 2. Proving `tarn_do` Contracts with `tarn_spec`

Keep specification proofs in a separate file from the contract so generated `Verified.bytecode` stays on `[propext, Quot.sound]`:

```lean
import Tarn.Tx.Spec.Auto
open Tarn Tarn.Surface Std.WP
```

`tarn_spec` automatically enables `vcgen` for straight-line `Pure` triples. Add `set_option experimental.vcgen true` only when writing manual `vcgen invariants` proofs for `Pure` loops.

### Five predicates
- `OnSuccess P x Q`: partial correctness (if the call returns, `Q` holds; reverts are allowed).
- `Succeeds P x Q`: total correctness (the call must return and satisfy `Q`; `Succeeds.onSuccess` weakens to `OnSuccess`).
- `Refines P x spec`: partial agreement with pure reference function `spec : Call -> α` (reverts allowed).
- `RefinesTotal P x spec`: total agreement with `spec` (must return and equal `spec cd`).
- `RevertsWhen P x (E := fun _ => True)`: mandatory revert with optional payload predicate `E`.

> **Critical pitfall**: `OnSuccess` and `Refines` are vacuously satisfied by a function that **always reverts**. Never switch a spec from `Succeeds`/`RefinesTotal` to `OnSuccess`/`Refines` just to get a proof to pass when valid inputs are required to return.

### Three EVM bytecode lift lemmas
Given `bytecode : Computes code fun cd => Outcome.of (entry cd)`, which `Verified.bytecode` is, for every `cd : TxCall` and `own : Own`:
- `h.runs bytecode` (`Succeeds` -> `∃ res, EVM.Runs cd own code (.pure res own) ∧ Q res cd.toCall`)
- `h.returns bytecode` (`OnSuccess` -> `∀ res t, EVM.Runs cd own code (.pure res t) → Q res cd.toCall`)
- `h.runs bytecode` (`RevertsWhen` -> `∃ e, EVM.Runs cd own code (.reverts e) ∧ E e`)

### Single-shot loop verification
Run `plain_kernel f` once for the definition and rewrite with `rw [f.stdCore]` before loop verification. Supply `vcgen invariants` with a predicate over the loop index, loop state, and call. Early `break` passes its state directly to post-loop `require!` and `return` in one `vcgen` pass (see `formal/Test/NewtonSpecTest.lean`).

Run `tarn audit --claim Spec.my_spec` so `tarn audit` checks the theorem, prints its premises and selected pins, and reports its transitive axioms (`[propext, Classical.choice, Quot.sound]` via `Std.WP`; add `--strict-axioms` to require `[propext, Quot.sound]` only).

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
Run `tarn test` (or `tarn test --fuzz 128` to differentially fuzz against the Lean evaluator). For gas reports on Foundry tests, run `tarn test -- --gas-report` (or `evmrun prof` for opcode/loop profiling).

For production contracts, export the verified runtime and run Foundry (`forge test`):
```sh
tarn build          # proves, then writes out/I<Name>.sol and out/<Name>Deploy.sol
forge test -vv
```
Import both generated files in Solidity tests (`import {ISum} from "../out/ISum.sol";` and `import {SumDeploy} from "../out/SumDeploy.sol";`, then `sum = SumDeploy.deploy();`).

## 4. Auditing Deployed Bytecode

```sh
cast code "$ADDRESS" --rpc-url "$RPC_URL" > deployed.hex
tarn audit deployed.hex
```

- For packed ROM (`out/Witness.packed`) or facet-split (`out/bundle.json`) deployments: fetch and audit the main/router contract plus every packed account or facet address at the same block.
- Check EIP-7702 delegation status on pinned addresses.
