/-
STATEMENTS for two functions written with `do`.

What to read. `pow_bytecode` and `sumChecked_bytecode` state ordinary Lean
functions that return `May (List Nat)`: the functions (`Do/Pow.lean`,
`Do/Sum.lean`, with `Exp64.log2`, `Exp64.pow2` and `Calldata.sumFrom`
which they call, in the examples), what they are written with
(`formal/Adder/Plain.lean`: `May`, which is `Except (List Nat)`, and
`Outcome.of`, which reads a value returned as the words returned and the
bytes raised as the bytes of the revert; the arithmetic on words,
`iterate`, `dataSize`, `callValue`), Lean's own `do`, `if`, `throw` and
Nat's `+`, `*`, `-`, `<`, `≤`, `=`, and `Evm.lean` with `Call`, `W` and
`Outcome` from `Lang.lean`. Nothing of the kernel language, of `Do.lean`
or of the reader: a `+` of the function is Nat's, whatever the code does
to compute it.

The checker, its soundness proof, `Do.lean` and the generated artifact
files need no review: Lean's kernel checks them.

What these do not say. That the functions are the examples' (`Exp64.powChecked`,
`Calldata.sumChecked`): `make same` and `make diff` compare the codes, by
bytes and by runs, and no theorem here states it. The model has no gas.
-/
import Adder.Sound
import Do.Pow
import Do.PowArtifact
import Do.Sum
import Do.SumCheckedArtifact

open Adder

namespace Do

/-! The modulus is the default `P`; the functions compute on words alone. -/
example : (compile powChecked.kernel).modulus = P := rfl
example : (compile sumChecked.kernel).modulus = P := rfl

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

end Do
