/-
STATEMENTS for the BabyJubJub public-key check.

What to read: the kernels (`BabyJubJub/Source.lean`), and in the compiler's
`formal/Adder`, `Lang.lean` (what a kernel means) and `Evm.lean` (what the
opcodes do, and what `Returns` says). The checker, its soundness proof and the
generated artifact files need no review: Lean's kernel checks them.

Each theorem says the bytes compute the kernel. That the kernel is the curve's
group law, or that the kernels agree, is not proved here.
-/
import Adder.Sound
import BabyJubJub.Source
import BabyJubJub.KeyArtifact
import BabyJubJub.KeyEarlyArtifact
import BabyJubJub.KeyRequireArtifact
import BabyJubJub.ContractArtifact
import BabyJubJub.ContractRefined
import BabyJubJub.KeyRefined
import BabyJubJub.KeyEarlyRefined
import BabyJubJub.KeyRequireRefined

open Adder

namespace BabyJubJub

/-- The bytes compiled from `isValidPublicKey`. -/
def keyCode : List Nat := KeyArtifact.code

/-- On every calldata the code returns what `isValidPublicKey` denotes. -/
theorem key_bytecode (cd : Calldata) (hcd : ∀ o, cd o < W) :
    Returns cd keyCode (denote isValidPublicKey cd) :=
  KeyArtifact.returns cd hcd

/-- info: 'BabyJubJub.key_bytecode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms key_bytecode

/-- The bytes compiled from `isValidPublicKeyEarly`. -/
def keyEarlyCode : List Nat := KeyEarlyArtifact.code

/-- On every calldata the code returns what `isValidPublicKeyEarly` denotes,
    whether or not it goes on to multiply by 8. -/
theorem key_early_bytecode (cd : Calldata) (hcd : ∀ o, cd o < W) :
    Returns cd keyEarlyCode (denote isValidPublicKeyEarly cd) :=
  KeyEarlyArtifact.returns cd hcd

/-- info: 'BabyJubJub.key_early_bytecode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms key_early_bytecode

/-- The bytes compiled from `requireValidPublicKey`. -/
def keyRequireCode : List Nat := KeyRequireArtifact.code

/-- On every calldata the code does what `requireValidPublicKey` says: it
    reverts where one of its two requirements fails, and returns nothing
    where both hold. -/
theorem key_require_bytecode (cd : Calldata) (hcd : ∀ o, cd o < W) :
    Runs cd keyRequireCode (outcome requireValidPublicKey cd) :=
  KeyRequireArtifact.runs cd hcd

/-- info: 'BabyJubJub.key_require_bytecode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms key_require_bytecode

/-- The bytes compiled from `contract`. -/
def contractCode : List Nat := ContractArtifact.code

/-- On every calldata the code does what `contract` says. A call whose first
    four bytes are the selector of `isValidPublicKey(uint256,uint256)` gets
    what `isValidPublicKeyEarly` returns; one with the selector of
    `requireValidPublicKey(uint256,uint256)` returns nothing, or reverts as
    that kernel does; any other call reverts. -/
theorem contract_bytecode (cd : Calldata) (hcd : ∀ o, cd o < W) :
    Runs cd contractCode (dispatch contract cd) :=
  ContractArtifact.runs cd hcd

/-- info: 'BabyJubJub.contract_bytecode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms contract_bytecode

/-! The same kernels, proved in two layers: the code computes the kernel of
    words it was laid out from, and that kernel computes the source. The bytes
    are the ones above. -/

theorem key_refined (cd : Calldata) (hcd : ∀ o, cd o < W) :
    Runs cd KeyRefined.code (outcome isValidPublicKey cd) :=
  KeyRefined.runs cd hcd

/-- info: 'BabyJubJub.key_refined' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms key_refined

theorem key_early_refined (cd : Calldata) (hcd : ∀ o, cd o < W) :
    Runs cd KeyEarlyRefined.code (outcome isValidPublicKeyEarly cd) :=
  KeyEarlyRefined.runs cd hcd

/-- info: 'BabyJubJub.key_early_refined' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms key_early_refined

theorem key_require_refined (cd : Calldata) (hcd : ∀ o, cd o < W) :
    Runs cd KeyRequireRefined.code (outcome requireValidPublicKey cd) :=
  KeyRequireRefined.runs cd hcd

/-- info: 'BabyJubJub.key_require_refined' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms key_require_refined

/-- The contract in two layers: the dispatcher is words already, and each
    function is checked against its kernel of words from its entry. -/
theorem contract_refined (cd : Calldata) (hcd : ∀ o, cd o < W) :
    Runs cd ContractRefined.code (dispatch contract cd) :=
  ContractRefined.runs cd hcd

/-- info: 'BabyJubJub.contract_refined' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms contract_refined

end BabyJubJub
