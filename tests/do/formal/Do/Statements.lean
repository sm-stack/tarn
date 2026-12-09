/-
STATEMENTS for functions written with `do`.

What to read. Each theorem states an ordinary Lean function that returns
`May (List Nat)`: the functions (`Do/Pow.lean`, `Do/Sum.lean`, with
`Exp64.log2`, `Exp64.pow2` and `Calldata.sumFrom` which they call, in the
examples; `Do/For.lean`, with `Merkle.hashPair` and
`Control.roundConstants`), what they are written with
(`formal/Adder/Plain.lean`: `May`, which is `Except (List Nat)`, and
`Outcome.of`, which reads a value returned as the words returned and the
bytes raised as the bytes of the revert; the arithmetic on words,
`iterate`, `dataSize`, `callValue`, the hash, the field arithmetic and
`entryAt`), Lean's own `do`, `if`, `throw`, `for ... in [0:n]` with
`let mut`, and Nat's `+`, `*`, `-`, `<`, `≤`, `=`, and `Evm.lean` with `Call`, `W` and
`Outcome` from `Lang.lean`. Nothing of the kernel language, of `Do.lean`
or of the reader: a `+` of the function is Nat's, whatever the code does
to compute it.

The checker, its soundness proof, `Do.lean` and the generated artifact
files need no review: Lean's kernel checks them.

What these do not say. That the functions are the examples' (`Exp64.powChecked`,
`Calldata.sumChecked`, `Merkle.verify`, `Merkle.verifyAt`,
`Control.roundsPlain`): `make same` and `make diff` compare the codes, by
bytes and by runs, and no theorem here states it. The hash is a parameter
(`Chain`): nothing here is about Keccak-256. The model has no gas.
-/
import Adder.Sound
import Do.Pow
import Do.PowArtifact
import Do.Sum
import Do.SumCheckedArtifact
import Do.For
import Do.VerifyArtifact
import Do.VerifyAtArtifact
import Do.RoundsArtifact

open Adder

namespace Do

/-! The modulus is the default `P`; the functions compute on words alone. -/
example : (compile powChecked.kernel).modulus = P := rfl
example : (compile sumChecked.kernel).modulus = P := rfl
example : (compile verify.kernel).modulus = P := rfl
example : (compile verifyAt.kernel).modulus = P := rfl
example : (compile rounds.kernel).modulus = P := rfl

/-- The bytes compiled from `powChecked`. -/
def powCode : List Nat := PowArtifact.code

/-- On every call the code does what `powChecked` does: it returns the
    words the function returns, or reverts with the bytes it raises. -/
theorem pow_bytecode (cd : Call) : Runs cd powCode (.of (powChecked cd)) :=
  PowArtifact.function cd

/-- info: 'Do.pow_bytecode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms pow_bytecode

/-- The bytes compiled from `sumChecked`. -/
def sumCheckedCode : List Nat := SumCheckedArtifact.code

/-- On every call the code does what `sumChecked` does. -/
theorem sumChecked_bytecode (cd : Call) : Runs cd sumCheckedCode (.of (sumChecked cd (cd 4))) :=
  SumCheckedArtifact.function cd

/-- info: 'Do.sumChecked_bytecode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms sumChecked_bytecode


/-- The bytes compiled from `verify`. -/
def verifyCode : List Nat := VerifyArtifact.code

/-- On every call the code does what `verify` does, its path walked by a `for`. -/
theorem verify_bytecode (cd : Call) : Runs cd verifyCode (.of (verify cd (cd 4) (cd 36) (cd 68))) :=
  VerifyArtifact.function cd

/-- info: 'Do.verify_bytecode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms verify_bytecode

/-- The bytes compiled from `verifyAt`. -/
def verifyAtCode : List Nat := VerifyAtArtifact.code

/-- On every call the code does what `verifyAt` does, an `if` in its `for`. -/
theorem verifyAt_bytecode (cd : Call) :
    Runs cd verifyAtCode (.of (verifyAt cd (cd 4) (cd 36) (cd 68) (cd 100))) :=
  VerifyAtArtifact.function cd

/-- info: 'Do.verifyAt_bytecode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms verifyAt_bytecode

/-- The bytes compiled from `rounds`. -/
def roundsCode : List Nat := RoundsArtifact.code

/-- On every call the code does what `rounds` does: it reverts with no data
    where `n` is 17 or more, and else returns what the `for` leaves. -/
theorem rounds_bytecode (cd : Call) : Runs cd roundsCode (.of (rounds (cd 4) (cd 36))) :=
  RoundsArtifact.function cd

/-- info: 'Do.rounds_bytecode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms rounds_bytecode

end Do
