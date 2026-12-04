/-
STATEMENTS for the field arithmetic written plainly.

What to read: the kernel (`Algebra/Plain.lean`), and in the compiler's
`formal/Adder`, `Lang.lean` (what a kernel means) and `Evm.lean` (what the
opcodes do, and what `Returns` says). The checker, its soundness proof and the
generated artifact file need no review: Lean's kernel checks them.

`both_bytecode` states an ordinary Lean function. To read it takes the
function (`Algebra/Both.lean`), the arithmetic it is written with
(`formal/Adder/Plain.lean`, and `P` in `Lang.lean`), and `Evm.lean` with
`Call` and `W`: nothing of the kernel language.

`gold_bytecode` states an ordinary Lean function too, of arithmetic modulo
another number: the Goldilocks prime, which the function names in each
`Mod.add`, `Mod.mul` and `Mod.neg` (`Algebra/Gold.lean`, with those three in
`formal/Adder/Plain.lean`). Each kernel here has one modulus, pinned below.

`ext4_bytecode` and `ext5_bytecode` state two more such functions, the
products in the quartic and the quintic extension of the KoalaBear field
(`Algebra/Koala.lean`), modulo that field's order.

`packed4_bytecode` and `packed5_bytecode` state the same two products as
sol-whir-p3 computes them, on elements packed in one word
(`Algebra/Packed.lean`): functions of words alone, read with the word
arithmetic of `Plain.lean`. Neither says its function is the product of
`ext4Mul` or `ext5Mul`: that is checked only by running the Solidity they
follow.

`mixed_bytecode` is about one contract of `both` and `goldRound`: two
functions with different moduli. Its meaning is `dispatch` (`Dispatch.lean`),
which gives each call to the kernel its selector names.
-/
import Adder.Sound
import Algebra.Plain
import Algebra.PlainArtifact
import Algebra.Both
import Algebra.BothArtifact
import Algebra.Gold
import Algebra.GoldArtifact
import Algebra.Mixed
import Algebra.MixedArtifact
import Algebra.Koala
import Algebra.Ext4Artifact
import Algebra.Ext5Artifact
import Algebra.Packed
import Algebra.Packed4Artifact
import Algebra.Packed5Artifact

open Adder

namespace Algebra

/-- The modulus of `plain` is `P`, the one a kernel has when it names none. -/
example : (compile plain).modulus = P := rfl

/-- The modulus of `both`'s kernel is `P`: the function is written with
    `fadd`, `fmul` and `fneg`. -/
example : (compile both.kernel).modulus = P := rfl

/-- The modulus of `goldRound`'s kernel is the Goldilocks prime. -/
example : (compile goldRound.kernel).modulus = gold := rfl

/-- The modulus of the two products' kernels is the KoalaBear field's order. -/
example : (compile ext4Mul.kernel).modulus = koala := rfl
example : (compile ext5Mul.kernel).modulus = koala := rfl

/-- The products on packed words name no modulus and reduce by none: each
    `%` there is a MOD of words. -/
example : (compile packed4Mul.kernel).modulus = P := rfl
example : (compile packed5Mul.kernel).modulus = P := rfl

/-- The bytes compiled from `plain`. -/
def plainCode : List Nat := PlainArtifact.code

/-- On every calldata the code returns what `plain` denotes: the kernel as it
    is written, though the code takes `x + y` once and adds no zero. -/
theorem plain_bytecode (cd : Call) (hcd : ∀ o, cd o < W) : Returns cd plainCode (denote plain cd) :=
  PlainArtifact.returns cd hcd

/-- info: 'Algebra.plain_bytecode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms plain_bytecode

/-- The bytes compiled from the function `both`. -/
def bothCode : List Nat := BothArtifact.code

/-- On every calldata the code returns the two numbers `both` gives for the
    two argument words. -/
theorem both_bytecode (cd : Call) (hcd : ∀ o, cd o < W) :
    Returns cd bothCode (both (cd 4) (cd 36)) := by
  have h : Returns cd bothCode (denote both.kernel cd) := BothArtifact.returns cd hcd
  rwa [both.denote] at h

/-- info: 'Algebra.both_bytecode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms both_bytecode

/-- The bytes compiled from the function `goldRound`. -/
def goldCode : List Nat := GoldArtifact.code

/-- On every calldata the code returns the three numbers `goldRound` gives
    for the three argument words: arithmetic modulo the Goldilocks prime. -/
theorem gold_bytecode (cd : Call) (hcd : ∀ o, cd o < W) :
    Returns cd goldCode (goldRound (cd 4) (cd 36) (cd 68)) := by
  have h : Returns cd goldCode (denote goldRound.kernel cd) := GoldArtifact.returns cd hcd
  rwa [goldRound.denote] at h

/-- info: 'Algebra.gold_bytecode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms gold_bytecode

/-- The bytes compiled from the function `ext4Mul`. -/
def ext4Code : List Nat := Ext4Artifact.code

/-- On every call the code returns the four coefficients `ext4Mul` gives for
    the eight argument words. -/
theorem ext4_bytecode (cd : Call) (hcd : ∀ o, cd o < W) :
    Returns cd ext4Code (ext4Mul (cd 4) (cd 36) (cd 68) (cd 100) (cd 132) (cd 164) (cd 196) (cd 228)) := by
  have h : Returns cd ext4Code (denote ext4Mul.kernel cd) := Ext4Artifact.returns cd hcd
  rwa [ext4Mul.denote] at h

/-- info: 'Algebra.ext4_bytecode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ext4_bytecode

/-- The bytes compiled from the function `ext5Mul`. -/
def ext5Code : List Nat := Ext5Artifact.code

/-- On every call the code returns the five coefficients `ext5Mul` gives for
    the ten argument words. -/
theorem ext5_bytecode (cd : Call) (hcd : ∀ o, cd o < W) :
    Returns cd ext5Code
      (ext5Mul (cd 4) (cd 36) (cd 68) (cd 100) (cd 132) (cd 164) (cd 196) (cd 228) (cd 260) (cd 292)) := by
  have h : Returns cd ext5Code (denote ext5Mul.kernel cd) := Ext5Artifact.returns cd hcd
  rwa [ext5Mul.denote] at h

/-- info: 'Algebra.ext5_bytecode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ext5_bytecode

/-- The bytes compiled from the function `packed4Mul`. -/
def packed4Code : List Nat := Packed4Artifact.code

/-- On every call the code returns the word `packed4Mul` gives for the two
    argument words. -/
theorem packed4_bytecode (cd : Call) (hcd : ∀ o, cd o < W) :
    Returns cd packed4Code [packed4Mul (cd 4) (cd 36)] := by
  have h : Returns cd packed4Code (denote packed4Mul.kernel cd) := Packed4Artifact.returns cd hcd
  rwa [packed4Mul.denote] at h

/-- info: 'Algebra.packed4_bytecode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms packed4_bytecode

/-- The bytes compiled from the function `packed5Mul`. -/
def packed5Code : List Nat := Packed5Artifact.code

/-- On every call the code returns the word `packed5Mul` gives for the two
    argument words. -/
theorem packed5_bytecode (cd : Call) (hcd : ∀ o, cd o < W) :
    Returns cd packed5Code [packed5Mul (cd 4) (cd 36)] := by
  have h : Returns cd packed5Code (denote packed5Mul.kernel cd) := Packed5Artifact.returns cd hcd
  rwa [packed5Mul.denote] at h

/-- info: 'Algebra.packed5_bytecode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms packed5_bytecode

/-- The bytes compiled from `mixed`. -/
def mixedCode : List Nat := MixedArtifact.code

/-- On every calldata the code does what `mixed` says: a call with the
    selector of `both(uint256,uint256)` gets what that kernel returns, modulo
    `P`; one with the selector of `goldRound(uint256,uint256,uint256)` what
    that kernel returns, modulo `gold`; any other call reverts. -/
theorem mixed_bytecode (cd : Call) (hcd : ∀ o, cd o < W) :
    Runs cd mixedCode (dispatch mixed cd) :=
  MixedArtifact.runs cd hcd

/-- info: 'Algebra.mixed_bytecode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms mixed_bytecode

end Algebra
