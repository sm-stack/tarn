/-
STATEMENTS for the Poseidon hash.

What to read: the function and its constants (`Poseidon/T3.lean`,
`Poseidon/SBox.lean`, `Poseidon/Consts.lean`), the
arithmetic it is written with
(`formal/Adder/Plain.lean`, and `P` in `Lang.lean`), `List.foldl`, and
`Evm.lean` with `Call` and `W`: nothing of the kernel language. The
checker, its soundness proof and the generated artifact files need no
review: Lean's kernel checks them.

The theorem says the bytes compute the function. That the function is the
Poseidon hash of the paper for these parameters, or what the library
deployed at the same interface computes, is not proved: the example's check
runs both on 5,000 inputs.
-/
import Adder.Sound
import Poseidon.T3
import Poseidon.T3Artifact

open Adder

namespace Poseidon

/-! The modulus of the kernel is `P`, the BN254 scalar field's order:
    the one a kernel has when it names none (`Compiled` in `Lang.lean`). -/

example : (compile poseidonT3.kernel).modulus = P := rfl

/-- The bytes compiled from `poseidonT3`. -/
def t3Code : List Nat := T3Artifact.code

/-- On every calldata the code returns `poseidonT3` of the two argument
    words. The selector is not examined, and nothing but the two words is
    read. -/
theorem poseidonT3_bytecode (cd : Call) :
    Returns cd t3Code [poseidonT3 (cd 4) (cd 36)] := by
  have h : Returns cd t3Code (denote poseidonT3.kernel cd) := T3Artifact.returns cd
  rwa [poseidonT3.denote] at h

/-- info: 'Poseidon.poseidonT3_bytecode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms poseidonT3_bytecode


end Poseidon
