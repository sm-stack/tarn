/-
STATEMENTS for the Poseidon2 kernels: the permutation, and the sponge over
two to five inputs.

What to read: `Poseidon2/Source.lean` and `Poseidon2/Sponge.lean` (the
kernels), and in the compiler's `formal/Adder`, `Lang.lean` (`eval`, what a
kernel means), `Build.lean` (`outcome`, what a call of one does) and
`Evm.lean` (what the opcodes do, and what `Returns` and `Runs` say). The checker, its soundness proof and
the generated artifact files need no review: Lean's kernel checks them.

`permutePlain_bytecode` states ordinary Lean functions. To read it takes
those functions and their constants (`Poseidon2/Plain.lean`,
`Poseidon2/Consts.lean`), the arithmetic they are written with
(`formal/Adder/Plain.lean`, and `P` in `Lang.lean`), `List.foldl`, and
`Evm.lean` with `Calldata` and `W`: nothing of the kernel language.
-/
import Adder.Sound
import Poseidon2.Source
import Poseidon2.Artifact
import Poseidon2.LoopArtifact
import Poseidon2.Sponge
import Poseidon2.SpongeArtifact
import Poseidon2.Plain
import Poseidon2.PlainArtifact

open Adder

namespace Poseidon2

/-! The modulus of each kernel here is `P`, the BN254 scalar field's order:
    the one a kernel has when it names none (`Compiled` in `Lang.lean`). -/

example : (compile permutePlain.kernel).modulus = P := rfl

/-! The two written with `Build` are too long for the elaborator to unfold:
    the same `rfl`, checked by Lean's kernel alone (`kernel_rfl`). -/

kernel_rfl permute_modulus : (compile permute).modulus = P
kernel_rfl hashUpTo5_modulus : (compile hashUpTo5).modulus = P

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

/-- The bytes compiled from `permutePlain`: those of `permuteCode`. -/
def permutePlainCode : List Nat := PlainArtifact.code

/-- On every calldata the code returns the four numbers `permutePlain` gives
    for the four argument words. -/
theorem permutePlain_bytecode (cd : Calldata) (hcd : ∀ o, cd o < W) :
    Returns cd permutePlainCode (permutePlain (cd 4) (cd 36) (cd 68) (cd 100)) := by
  have h : Returns cd permutePlainCode (denote permutePlain.kernel cd) := PlainArtifact.returns cd hcd
  rwa [permutePlain.denote] at h

/-- info: 'Poseidon2.permutePlain_bytecode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms permutePlain_bytecode

end Poseidon2
