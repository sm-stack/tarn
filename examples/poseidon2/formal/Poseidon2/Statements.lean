/-
STATEMENTS for the Poseidon2 permutation kernel.

What to read: `Poseidon2/Source.lean` (the kernel), and in the compiler's
`formal/Adder`, `Lang.lean` (`eval`, what a kernel means) and `Evm.lean` (what
the opcodes do, and what `Returns` says). The checker, its soundness proof and
the generated artifact files need no review: Lean's kernel checks them.
-/
import Adder.Sound
import Poseidon2.Source
import Poseidon2.Artifact
import Poseidon2.LoopArtifact

open Adder

namespace Poseidon2

/-- The straight-line build. -/
def permuteCode : List Nat := Artifact.code

/-- The build that runs the 56 partial rounds as a loop over a table of constants. -/
def permuteLoopCode : List Nat := LoopArtifact.code

/-- On every calldata, the straight-line bytecode returns exactly what `permute`
    denotes: the four output lanes, as canonical field elements. -/
theorem permute_bytecode (cd : Calldata) (hcd : ∀ o, cd o < W) :
    Returns cd permuteCode (denote permute cd) :=
  Artifact.returns cd hcd

/-- The same for the loop build. -/
theorem permute_loop_bytecode (cd : Calldata) (hcd : ∀ o, cd o < W) :
    Returns cd permuteLoopCode (denote permute cd) :=
  LoopArtifact.returns cd hcd

/-- info: 'Poseidon2.permute_bytecode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms permute_bytecode

/-- info: 'Poseidon2.permute_loop_bytecode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms permute_loop_bytecode

end Poseidon2
