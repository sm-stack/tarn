/-
STATEMENTS for the kernel written plainly.

What to read: the kernel (`Algebra/Plain.lean`), and in the compiler's
`formal/Adder`, `Lang.lean` (what a kernel means) and `Evm.lean` (what the
opcodes do, and what `Returns` says). The checker, its soundness proof and the
generated artifact file need no review: Lean's kernel checks them.
-/
import Adder.Sound
import Algebra.Plain
import Algebra.PlainArtifact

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

end Algebra
