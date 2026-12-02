/-
STATEMENTS for the kernels with control flow.

What to read: the kernel (`Control/Pick.lean`), and in the compiler's
`formal/Adder`, `Lang.lean` (what a kernel means) and `Evm.lean` (what the
opcodes do, and what `Returns` says). The checker, its soundness proof and the
generated artifact files need no review: Lean's kernel checks them.
-/
import Adder.Sound
import Control.Pick
import Control.PickArtifact

open Adder

namespace Control

/-- The bytes compiled from `pick`. -/
def pickCode : List Nat := PickArtifact.code

/-- On every calldata the code returns what `pick` denotes, whichever side it takes. -/
theorem pick_bytecode (cd : Calldata) (hcd : ∀ o, cd o < W) : Returns cd pickCode (denote pick cd) :=
  PickArtifact.returns cd hcd

/-- info: 'Control.pick_bytecode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms pick_bytecode

end Control
