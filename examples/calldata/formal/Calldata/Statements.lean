/-
STATEMENTS for the kernels that read the call: an array of its data, the
data's length, and the value sent.

What to read. `sum_bytecode`, `sumChecked_bytecode`, `horner_bytecode`,
`hornerChecked_bytecode` and `peek_bytecode` state ordinary Lean functions:
the functions (`Calldata/Sum.lean`, `Calldata/Horner.lean`,
`Calldata/Peek.lean`), what they are written with (`formal/Adder/Plain.lean`:
the arithmetic, `iterate`, `dataSize`, `callValue` and `Outcome.require`;
`Call`, `P` and `Outcome` in `Lang.lean`), and `Evm.lean` with `W`. Nothing
of the kernel language, and no loop of it. `sumBuild_bytecode` is about a
kernel written with `Build` (`Calldata/Build.lean`): for that one `Lang.lean`
says what a kernel means.

The checker, its soundness proof and the generated artifact files need no
review: Lean's kernel checks them.

What these do not say. A function reads calldata as the EVM does: past the
end of the data a real call finds zeros, and `sum`, `horner` and `sumBuild`
check nothing, so a length that runs past the data adds zeros where
Solidity reverts. `sumChecked` and `hornerChecked` require what Solidity
requires and revert as it does. That an array read this way is the array a
Solidity caller passed is the ABI's layout, which the functions spell out
and no theorem here states. The model has no gas: a length so long that a
real call runs out of gas still has an answer here.
-/
import Adder.Sound
import Calldata.Build
import Calldata.SumBuildArtifact
import Calldata.Sum
import Calldata.SumArtifact
import Calldata.SumCheckedArtifact
import Calldata.Horner
import Calldata.HornerArtifact
import Calldata.HornerCheckedArtifact
import Calldata.Peek
import Calldata.PeekArtifact

open Adder

namespace Calldata

/-! The modulus of each kernel here is `P`, the BN254 scalar field's order:
    the one a kernel has when it names none (`Compiled` in `Lang.lean`).
    Only `horner` and `hornerChecked` reduce by it. -/

example : (compile sumBuild).modulus = P := rfl
example : (compile sum.kernel).modulus = P := rfl
example : (compile sumChecked.kernel).modulus = P := rfl
example : (compile horner.kernel).modulus = P := rfl
example : (compile hornerChecked.kernel).modulus = P := rfl
example : (compile peek.kernel).modulus = P := rfl

/-- The bytes compiled from `sumBuild`. -/
def sumBuildCode : List Nat := SumBuildArtifact.code

/-- On every call the code returns what `sumBuild` denotes. -/
theorem sumBuild_bytecode (cd : Call) (hcd : ∀ o, cd o < W) : Returns cd sumBuildCode (denote sumBuild cd) :=
  SumBuildArtifact.returns cd hcd

/-- info: 'Calldata.sumBuild_bytecode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms sumBuild_bytecode

/-- The bytes compiled from the function `sum`. -/
def sumCode : List Nat := SumArtifact.code

/-- On every call the code returns `sum` of the call and its first argument
    word: the words of the array that starts there, added up. -/
theorem sum_bytecode (cd : Call) (hcd : ∀ o, cd o < W) : Returns cd sumCode [sum cd (cd 4)] := by
  have h : Returns cd sumCode (denote sum.kernel cd) := SumArtifact.returns cd hcd
  rwa [sum.denote] at h

/-- info: 'Calldata.sum_bytecode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms sum_bytecode

/-- The bytes compiled from the function `sumChecked`. -/
def sumCheckedCode : List Nat := SumCheckedArtifact.code

/-- On every call the code does what `sumChecked` says: it reverts with no
    data where one of the function's requirements fails, and returns the
    sum where none does. -/
theorem sumChecked_bytecode (cd : Call) (hcd : ∀ o, cd o < W) :
    Runs cd sumCheckedCode (sumChecked cd (cd 4)) := by
  have h : Runs cd sumCheckedCode (outcome sumChecked.kernel cd) := SumCheckedArtifact.runs cd hcd
  rwa [sumChecked.outcome] at h

/-- info: 'Calldata.sumChecked_bytecode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms sumChecked_bytecode

/-- The bytes compiled from the function `horner`. -/
def hornerCode : List Nat := HornerArtifact.code

/-- On every call the code returns `horner` of the call and its two argument
    words: the polynomial whose coefficients are the array, at the point. -/
theorem horner_bytecode (cd : Call) (hcd : ∀ o, cd o < W) : Returns cd hornerCode [horner cd (cd 4) (cd 36)] := by
  have h : Returns cd hornerCode (denote horner.kernel cd) := HornerArtifact.returns cd hcd
  rwa [horner.denote] at h

/-- info: 'Calldata.horner_bytecode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms horner_bytecode

/-- The bytes compiled from the function `hornerChecked`. -/
def hornerCheckedCode : List Nat := HornerCheckedArtifact.code

/-- On every call the code does what `hornerChecked` says. -/
theorem hornerChecked_bytecode (cd : Call) (hcd : ∀ o, cd o < W) :
    Runs cd hornerCheckedCode (hornerChecked cd (cd 4) (cd 36)) := by
  have h : Runs cd hornerCheckedCode (outcome hornerChecked.kernel cd) := HornerCheckedArtifact.runs cd hcd
  rwa [hornerChecked.outcome] at h

/-- info: 'Calldata.hornerChecked_bytecode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms hornerChecked_bytecode

/-- The bytes compiled from the function `peek`. -/
def peekCode : List Nat := PeekArtifact.code

/-- On every call the code returns the three numbers `peek` gives: a
    calldata word at an offset it computes, the length of the data, and the
    value sent. -/
theorem peek_bytecode (cd : Call) (hcd : ∀ o, cd o < W) : Returns cd peekCode (peek cd (cd 4)) := by
  have h : Returns cd peekCode (denote peek.kernel cd) := PeekArtifact.returns cd hcd
  rwa [peek.denote] at h

/-- info: 'Calldata.peek_bytecode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms peek_bytecode

end Calldata
