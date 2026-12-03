/-
STATEMENTS for the Poseidon2 kernels: the permutation, and the sponge over
two to five inputs.

What to read: `Poseidon2/Source.lean` and `Poseidon2/Sponge.lean` (the
kernels), and in the compiler's `formal/Adder`, `Lang.lean` (`eval`, what a
kernel means), `Build.lean` (`outcome`, what a call of one does) and
`Evm.lean` (what the opcodes do, and what `Returns` and `Runs` say). The checker, its soundness proof and
the generated artifact files need no review: Lean's kernel checks them.
-/
import Adder.Sound
import Poseidon2.Source
import Poseidon2.Artifact
import Poseidon2.LoopArtifact
import Poseidon2.Refined
import Poseidon2.LoopRefined
import Poseidon2.Sponge
import Poseidon2.SpongeArtifact
import Poseidon2.SpongeRefined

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

/-- The same statement about the same straight-line build, proved in two
    layers: the code computes the kernel of words it was laid out from, and
    that kernel computes `permute`. -/
theorem permute_refined (cd : Calldata) (hcd : ∀ o, cd o < W) :
    Returns cd Refined.code (denote permute cd) :=
  Refined.returns cd hcd

/-- The two proofs are about the same bytes. -/
theorem refined_code : Refined.codeNat = Artifact.codeNat ∧ Refined.codeLen = Artifact.codeLen := by
  decide +kernel

/-- info: 'Poseidon2.permute_refined' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms permute_refined

/-- The loop build in two layers. Its kernel of words is a straight line:
    the code runs it as a loop of a fixed number of turns. -/
theorem permute_loop_refined (cd : Calldata) (hcd : ∀ o, cd o < W) :
    Returns cd LoopRefined.code (denote permute cd) :=
  LoopRefined.returns cd hcd

theorem loop_refined_code :
    LoopRefined.codeNat = LoopArtifact.codeNat ∧ LoopRefined.codeLen = LoopArtifact.codeLen := by
  decide +kernel

/-- info: 'Poseidon2.permute_loop_refined' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms permute_loop_refined

/-- info: 'Poseidon2.permute_bytecode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms permute_bytecode

/-- info: 'Poseidon2.permute_loop_bytecode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms permute_loop_bytecode

/-- The bytes compiled from `hashUpTo5`. -/
def spongeCode : List Nat := SpongeArtifact.code

/-- On every calldata the code does what `hashUpTo5` says: for a length
    outside two to five it reverts with the four bytes of
    `InvalidHashLength()`, and otherwise it returns the hash, after one
    permutation or two. -/
theorem sponge_bytecode (cd : Calldata) (hcd : ∀ o, cd o < W) :
    Runs cd spongeCode (outcome hashUpTo5 cd) :=
  SpongeArtifact.runs cd hcd

/-- info: 'Poseidon2.sponge_bytecode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms sponge_bytecode

/-- The same in two layers, over the same bytes. -/
theorem sponge_refined (cd : Calldata) (hcd : ∀ o, cd o < W) :
    Runs cd SpongeRefined.code (outcome hashUpTo5 cd) :=
  SpongeRefined.runs cd hcd

theorem sponge_refined_code :
    SpongeRefined.codeNat = SpongeArtifact.codeNat ∧ SpongeRefined.codeLen = SpongeArtifact.codeLen := by
  decide +kernel

/-- info: 'Poseidon2.sponge_refined' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms sponge_refined

end Poseidon2
