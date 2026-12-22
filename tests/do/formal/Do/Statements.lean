/-
STATEMENTS for functions written with `do`.

What to read. Each theorem states an ordinary Lean function that returns
`May (List Nat)`: the functions (`Do/Pow.lean`, `Do/Sum.lean`, with
`Exp64.log2`, `Exp64.pow2` and `Calldata.sumFrom` which they call, in the
examples; `Do/For.lean`, with `Merkle.hashPair` and
`Control.roundConstants`; `Do/Stop.lean`), what they are written with
(`formal/Tarn/Plain.lean`: `May`, which is `Except (List Nat)`, and
`Outcome.of`, which reads a value returned as the words returned and the
bytes raised as the bytes of the revert; the arithmetic on words,
`iterate`, `dataSize`, `callValue`, the hash, the field arithmetic and
`entryAt`), Lean's own `do`, `if`, `throw`, `for ... in [0:n]` with
`let mut` and `break`, and Nat's `+`, `*`, `-`, `<`, `≤`, `=`, and `Machine.lean` with `Call`, `W` and
`Outcome` from `Lang.lean`. Nothing of the kernel language, of `DoArr.lean`
or of the reader: a `+` of the function is Nat's, whatever the code does
to compute it.

The checker, its soundness proof, `DoArr.lean` and the generated artifact
files need no review: Lean's kernel checks them.

What these do not say. That the functions are the examples' (`Exp64.powChecked`,
`Calldata.sumChecked`, `Merkle.verify`, `Merkle.verifyAt`,
`Control.roundsPlain`): `make same` and `make diff` compare the codes, by
bytes and by runs, and no theorem here states it. That `sumUntil`,
`firstOver`, `mixUntil`, `largest` and `sumOdd` are the Solidity under `baseline/`: `make diff` runs both on
5,000 calls laid out as the ABI lays them out, and a call that is not so
laid out is not compared. The hash is a parameter
(`Chain`): nothing here is about Keccak-256. The model has no gas.

`Machine.lean` reads with `Tx/Tree.lean`. Each `_stock` theorem is what the
checker proves, on the machine of `Evm.lean`: a step of the proof, and
nothing to review.
-/
import Tarn.Proof.Machine
import Do.Pow
import Do.PowArtifact
import Do.Sum
import Do.SumCheckedArtifact
import Do.For
import Do.VerifyArtifact
import Do.VerifyAtArtifact
import Do.RoundsArtifact
import Do.Stop
import Do.SumUntilArtifact
import Do.FirstOverArtifact
import Do.MixUntilArtifact
import Do.LargestArtifact
import Do.SumOddArtifact

open Tarn
open Tx (TxCall Own)

namespace Do

/-! The modulus is the default `P`; the functions compute on words alone. -/
example : powChecked.kernel.modulus = P := rfl
example : sumChecked.kernel.modulus = P := rfl
example : verify.kernel.modulus = P := rfl
example : verifyAt.kernel.modulus = P := rfl
example : rounds.kernel.modulus = P := rfl
example : sumUntil.kernel.modulus = P := rfl
example : firstOver.kernel.modulus = P := rfl
example : largest.kernel.modulus = P := rfl
example : sumOdd.kernel.modulus = P := rfl

/-- The bytes compiled from `powChecked`. -/
noncomputable def powCode : List Nat := PowArtifact.code

theorem pow_stock (cd : Call) :
    Runs cd powCode (.of (powChecked cd (cd 4) (cd 36) (cd 68))) :=
  PowArtifact.function cd

/-- On every call the code does what `powChecked` does: it returns the
    words the function returns, or reverts with the bytes it raises. -/
theorem pow_bytecode (cd : TxCall) (own : Own) :
    EVM.Runs cd own powCode (EVM.ended own (.of (powChecked cd.toCall (cd.toCall 4) (cd.toCall 36) (cd.toCall 68)))) :=
  (EVM.runs_of_stock (by decide +kernel) pow_stock cd own :)

/-- info: 'Do.pow_bytecode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms pow_bytecode

/-- The bytes compiled from `sumChecked`. -/
noncomputable def sumCheckedCode : List Nat := SumCheckedArtifact.code

theorem sumChecked_stock (cd : Call) :
    Runs cd sumCheckedCode (.of (sumChecked cd (cd 4))) :=
  SumCheckedArtifact.function cd

/-- On every call the code does what `sumChecked` does. -/
theorem sumChecked_bytecode (cd : TxCall) (own : Own) :
    EVM.Runs cd own sumCheckedCode (EVM.ended own (.of (sumChecked cd.toCall (cd.toCall 4)))) :=
  (EVM.runs_of_stock (by decide +kernel) sumChecked_stock cd own :)

/-- info: 'Do.sumChecked_bytecode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms sumChecked_bytecode


/-- The bytes compiled from `verify`. -/
noncomputable def verifyCode : List Nat := VerifyArtifact.code

theorem verify_stock (cd : Call) :
    Runs cd verifyCode (.of (verify cd (cd 4) (cd 36) (cd 68))) :=
  VerifyArtifact.function cd

/-- On every call the code does what `verify` does, its path walked by a `for`. -/
theorem verify_bytecode (cd : TxCall) (own : Own) :
    EVM.Runs cd own verifyCode (EVM.ended own (.of (verify cd.toCall (cd.toCall 4) (cd.toCall 36) (cd.toCall 68)))) :=
  (EVM.runs_of_stock (by decide +kernel) verify_stock cd own :)

/-- info: 'Do.verify_bytecode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms verify_bytecode

/-- The bytes compiled from `verifyAt`. -/
noncomputable def verifyAtCode : List Nat := VerifyAtArtifact.code

theorem verifyAt_stock (cd : Call) :
    Runs cd verifyAtCode (.of (verifyAt cd (cd 4) (cd 36) (cd 68) (cd 100))) :=
  VerifyAtArtifact.function cd

/-- On every call the code does what `verifyAt` does, an `if` in its `for`. -/
theorem verifyAt_bytecode (cd : TxCall) (own : Own) :
    EVM.Runs cd own verifyAtCode (EVM.ended own (.of (verifyAt cd.toCall (cd.toCall 4) (cd.toCall 36) (cd.toCall 68) (cd.toCall 100)))) :=
  (EVM.runs_of_stock (by decide +kernel) verifyAt_stock cd own :)

/-- info: 'Do.verifyAt_bytecode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms verifyAt_bytecode

/-- The bytes compiled from `rounds`. -/
noncomputable def roundsCode : List Nat := RoundsArtifact.code

theorem rounds_stock (cd : Call) :
    Runs cd roundsCode (.of (rounds (cd 4) (cd 36))) :=
  RoundsArtifact.function cd

/-- On every call the code does what `rounds` does: it reverts with no data
    where `n` is 17 or more, and else returns what the `for` leaves. -/
theorem rounds_bytecode (cd : TxCall) (own : Own) :
    EVM.Runs cd own roundsCode (EVM.ended own (.of (rounds (cd.toCall 4) (cd.toCall 36)))) :=
  (EVM.runs_of_stock (by decide +kernel) rounds_stock cd own :)

/-- info: 'Do.rounds_bytecode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms rounds_bytecode

/-- The bytes compiled from `sumUntil`. -/
noncomputable def sumUntilCode : List Nat := SumUntilArtifact.code

theorem sumUntil_stock (cd : Call) :
    Runs cd sumUntilCode (.of (sumUntil cd (cd 4) (cd 36))) :=
  SumUntilArtifact.function cd

/-- On every call the code does what `sumUntil` does: it returns the sum
    of the words before the first zero, or reverts with `TooBig`'s four
    bytes where a word before it is over the limit. The `for` runs as many
    turns as the function's does: the code leaves it where it breaks or
    raises. -/
theorem sumUntil_bytecode (cd : TxCall) (own : Own) :
    EVM.Runs cd own sumUntilCode (EVM.ended own (.of (sumUntil cd.toCall (cd.toCall 4) (cd.toCall 36)))) :=
  (EVM.runs_of_stock (by decide +kernel) sumUntil_stock cd own :)

/-- info: 'Do.sumUntil_bytecode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms sumUntil_bytecode

/-- The bytes compiled from `firstOver`. -/
noncomputable def firstOverCode : List Nat := FirstOverArtifact.code

theorem firstOver_stock (cd : Call) :
    Runs cd firstOverCode (.of (firstOver cd (cd 4) (cd 36))) :=
  FirstOverArtifact.function cd

/-- On every call the code does what `firstOver` does, a `break` on one
    side of an `if` in its `for`. -/
theorem firstOver_bytecode (cd : TxCall) (own : Own) :
    EVM.Runs cd own firstOverCode (EVM.ended own (.of (firstOver cd.toCall (cd.toCall 4) (cd.toCall 36)))) :=
  (EVM.runs_of_stock (by decide +kernel) firstOver_stock cd own :)

/-- info: 'Do.firstOver_bytecode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms firstOver_bytecode

/-- The bytes compiled from `mixUntil`. -/
noncomputable def mixUntilCode : List Nat := MixUntilArtifact.code

theorem mixUntil_stock (cd : Call) :
    Runs cd mixUntilCode (.of (mixUntil cd (cd 4) (cd 36))) :=
  MixUntilArtifact.function cd

/-- On every call the code does what `mixUntil` does, a call of `blend`
    and a hash in each turn of a `for` it may leave. -/
theorem mixUntil_bytecode (cd : TxCall) (own : Own) :
    EVM.Runs cd own mixUntilCode (EVM.ended own (.of (mixUntil cd.toCall (cd.toCall 4) (cd.toCall 36)))) :=
  (EVM.runs_of_stock (by decide +kernel) mixUntil_stock cd own :)

/-- info: 'Do.mixUntil_bytecode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms mixUntil_bytecode

/-- The bytes compiled from `largest`. -/
noncomputable def largestCode : List Nat := LargestArtifact.code

theorem largest_stock (cd : Call) :
    Runs cd largestCode (.of (largest cd (cd 4) (cd 36))) :=
  LargestArtifact.function cd

/-- On every call the code does what `largest` does, the choice of each
    turn of its `for` computed with no branch. -/
theorem largest_bytecode (cd : TxCall) (own : Own) :
    EVM.Runs cd own largestCode (EVM.ended own (.of (largest cd.toCall (cd.toCall 4) (cd.toCall 36)))) :=
  (EVM.runs_of_stock (by decide +kernel) largest_stock cd own :)

/-- info: 'Do.largest_bytecode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms largest_bytecode

/-- The bytes compiled from `sumOdd`. -/
noncomputable def sumOddCode : List Nat := SumOddArtifact.code

theorem sumOdd_stock (cd : Call) :
    Runs cd sumOddCode (.of (sumOdd cd (cd 4) (cd 36))) :=
  SumOddArtifact.function cd

/-- On every call the code does what `sumOdd` does, a `break` and a
    `throw` inside a side of an `if` in a `for` included. -/
theorem sumOdd_bytecode (cd : TxCall) (own : Own) :
    EVM.Runs cd own sumOddCode (EVM.ended own (.of (sumOdd cd.toCall (cd.toCall 4) (cd.toCall 36)))) :=
  (EVM.runs_of_stock (by decide +kernel) sumOdd_stock cd own :)

/-- info: 'Do.sumOdd_bytecode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms sumOdd_bytecode

end Do
