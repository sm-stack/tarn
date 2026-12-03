/-
STATEMENTS for the field arithmetic written plainly.

What to read: the kernel (`Algebra/Plain.lean`), and in the compiler's
`formal/Adder`, `Lang.lean` (what a kernel means) and `Evm.lean` (what the
opcodes do, and what `Returns` says). The checker, its soundness proof and the
generated artifact file need no review: Lean's kernel checks them.

`both_bytecode` states an ordinary Lean function. To read it takes the
function (`Algebra/Both.lean`), the arithmetic it is written with
(`formal/Adder/Plain.lean`, and `P` in `Lang.lean`), and `Evm.lean` with
`Calldata` and `W`: nothing of the kernel language.

`gold_bytecode` states an ordinary Lean function too, of arithmetic modulo
another number: the Goldilocks prime, which the function names in each
`Mod.add`, `Mod.mul` and `Mod.neg` (`Algebra/Gold.lean`, with those three in
`formal/Adder/Plain.lean`). Each kernel here has one modulus, pinned below.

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

open Adder

namespace Algebra

/-- The modulus of `plain` is `P`, the one a kernel has when it names none. -/
example : (compile plain).modulus = P := rfl

/-- The modulus of `both`'s kernel is `P`: the function is written with
    `fadd`, `fmul` and `fneg`. -/
example : (compile both.kernel).modulus = P := rfl

/-- The modulus of `goldRound`'s kernel is the Goldilocks prime. -/
example : (compile goldRound.kernel).modulus = gold := rfl

/-- The bytes compiled from `plain`. -/
def plainCode : List Nat := PlainArtifact.code

/-- On every calldata the code returns what `plain` denotes: the kernel as it
    is written, though the code takes `x + y` once and adds no zero. -/
theorem plain_bytecode (cd : Calldata) (hcd : ∀ o, cd o < W) : Returns cd plainCode (denote plain cd) :=
  PlainArtifact.returns cd hcd

/-- info: 'Algebra.plain_bytecode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms plain_bytecode

/-- The bytes compiled from the function `both`. -/
def bothCode : List Nat := BothArtifact.code

/-- On every calldata the code returns the two numbers `both` gives for the
    two argument words. -/
theorem both_bytecode (cd : Calldata) (hcd : ∀ o, cd o < W) :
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
theorem gold_bytecode (cd : Calldata) (hcd : ∀ o, cd o < W) :
    Returns cd goldCode (goldRound (cd 4) (cd 36) (cd 68)) := by
  have h : Returns cd goldCode (denote goldRound.kernel cd) := GoldArtifact.returns cd hcd
  rwa [goldRound.denote] at h

/-- info: 'Algebra.gold_bytecode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms gold_bytecode

/-- The bytes compiled from `mixed`. -/
def mixedCode : List Nat := MixedArtifact.code

/-- On every calldata the code does what `mixed` says: a call with the
    selector of `both(uint256,uint256)` gets what that kernel returns, modulo
    `P`; one with the selector of `goldRound(uint256,uint256,uint256)` what
    that kernel returns, modulo `gold`; any other call reverts. -/
theorem mixed_bytecode (cd : Calldata) (hcd : ∀ o, cd o < W) :
    Runs cd mixedCode (dispatch mixed cd) :=
  MixedArtifact.runs cd hcd

/-- info: 'Algebra.mixed_bytecode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms mixed_bytecode

end Algebra
