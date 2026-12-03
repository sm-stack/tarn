/-
The two sources of the permutation are one function of the argument words:
`permute`, written with `Build` (`Source.lean`), and `permutePlain`, written
as ordinary functions (`Plain.lean`).

This is not proved from the sources. Each has a theorem about its own
bytecode, the two bytecodes are the same bytes, and a call of the model ends
one way (`Runs.unique`): so what the one source denotes is what the other
returns.

It holds only while the two bytecodes are the same. They are because the two
sources compute the same steps in the same order: the optimizer runs the
steps in the source's order, and no longer minds where a source first wrote
a constant. Were one source to compute in another order, or the optimizer
to choose the order itself, the two might get different bytes. Then
`same_code` no longer builds, and this file with it. That is not an error
in either source or in the optimizer: the file is then to be taken out, or
replaced by a proof from the sources.
-/
import Poseidon2.Statements

open Adder

namespace Poseidon2

/-- The two artifacts are the same bytes. -/
theorem same_code : permutePlainCode = permuteCode := by
  unfold permutePlainCode permuteCode PlainArtifact.code Artifact.code
  rfl

/-- On every calldata of words, `permute` denotes what `permutePlain` gives
    for the four argument words. -/
theorem permute_is_plain (cd : Calldata) (hcd : ∀ o, cd o < W) :
    denote permute cd = permutePlain (cd 4) (cd 36) (cd 68) (cd 100) := by
  have h := permutePlain_bytecode cd hcd
  rw [same_code] at h
  exact Outcome.returns.inj (Runs.unique (permute_bytecode cd hcd) h)

/-- info: 'Poseidon2.permute_is_plain' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms permute_is_plain

end Poseidon2
