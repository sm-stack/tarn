/-
The two sources of the sixteen rounds are one function of the argument
words: `sixteenBuild`, written with `Build`, and `sixteen`, an ordinary
function (`Sixteen.lean`).

This is not proved from the sources. Each has a theorem about its own
bytecode, the two bytecodes are the same bytes, and a call of the model ends
one way (`Runs.unique`): so what the one source denotes is what the other
returns.

It holds only while the two bytecodes are the same. They are because the two
sources compute the same steps in the same order. Were one source to
compute in another order, the two might get different bytes. Then
`same_code` no longer builds, and this file with it. That is not an error
in either source or in the optimizer: the file is then to be taken out, or
replaced by a proof from the sources. It is here as the one use of
`Runs.unique`.
-/
import Straight.Statements

open Adder

namespace Straight

/-- The two artifacts are the same bytes. -/
theorem same_code : sixteenCode = sixteenBuildCode := by
  unfold sixteenCode sixteenBuildCode SixteenArtifact.code SixteenBuildArtifact.code
  rfl

/-- On every calldata, `sixteenBuild` denotes what `sixteen` gives for the
    two argument words. -/
theorem sixteenBuild_is_sixteen (cd : Call) :
    denote sixteenBuild cd = sixteen (cd 4) (cd 36) := by
  have h := sixteen_bytecode cd
  rw [same_code] at h
  exact Outcome.returns.inj (Runs.unique (sixteenBuild_bytecode cd) h)

/-- info: 'Straight.sixteenBuild_is_sixteen' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms sixteenBuild_is_sixteen

end Straight
