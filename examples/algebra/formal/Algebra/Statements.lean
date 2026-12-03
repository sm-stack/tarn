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
-/
import Adder.Sound
import Algebra.Plain
import Algebra.PlainArtifact
import Algebra.Both
import Algebra.BothArtifact

open Adder

namespace Algebra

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

end Algebra
