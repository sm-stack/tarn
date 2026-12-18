# Verification, `Tarn.Spec`, Foundry Testing & Auditing

## 1. End-to-End Protocol Proofs (Soundness Bridge Pattern)

Compose `Verified.bytecode` directly with an upstream formal specification (as in `benchmarks/lean-sphincs-160/bridge/Bridge.lean`):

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
- `OnSuccess P x Q`: partial correctness (reverts allowed)
- `Succeeds P x Q`: total correctness (must return and satisfy `Q`; `Succeeds.onSuccess` weakens to `OnSuccess`)
- `Refines P x spec` / `RefinesTotal P x spec`: agreement with pure reference function `spec : Call -> α`
- `RevertsWhen P x (E := fun _ => True)`: mandatory revert with optional payload predicate `E`

### Three EVM bytecode lift lemmas
Given `bytecode : ∀ cd, Runs cd code (Outcome.of (entry cd))`:
- `h.runs bytecode` (`Succeeds` -> `∃ res, Returns cd code res ∧ Q res cd`)
- `h.returns bytecode` (`OnSuccess` -> `∀ res, Returns cd code res → Q res cd`)
- `h.runs bytecode` (`RevertsWhen` -> `∃ e, Runs cd code (.reverts e) ∧ E e`)

### Single-shot loop verification
Supply `vcgen invariants` with a predicate over the loop index, loop state, and call. Early `break` passes its state directly to post-loop `require!` and `return` in one `vcgen` pass (see `formal/Test/NewtonSpecTest.lean`).

Add `theorems = ["my_spec"]` at the top of `Tarn.toml` so `tarn ship` and `tarn audit` check the theorem and report its transitive axioms (`[propext, Classical.choice, Quot.sound]` via `Std.WP`).

## 3. Foundry Testing Workflow

Export the verified runtime and test with Forge:

```sh
tarn build
tarn export --sol
forge test -vv
```

Use Forge for unit tests, revert payload assertions (`Panic(0x11)`/`0x12`/`0x32`), differential tests against Solidity/Yul references, and fuzz suites. Use `[[bench]]` with `calldata_file = "fixtures/....bin"` in `Tarn.toml` for profile-guided optimization.

## 4. Auditing Deployed Bytecode

```sh
cast code "$ADDRESS" --rpc-url "$RPC_URL" > deployed.hex
tarn audit deployed.hex
```

- For external ROM builds: `tarn audit deployed.hex deployed.rom.hex`.
- For satellite bundles: fetch and audit Main plus every satellite address at the same block.
- Check EIP-7702 delegation status on pinned addresses.
