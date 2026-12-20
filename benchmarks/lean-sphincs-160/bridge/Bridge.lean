import Functional
import Statements.Correctness
import Statements.Security

open leanSphincs Tarn
-- Only the evaluation of verification is specialized to a concrete permutation.
-- The upstream security bounds quantify over the random permutation game.
namespace Bridge

theorem standard_verifier (pk : Spec.Bytes) (m : Vector UInt8 Spec.MSG_LEN)
    (sig : Spec.Bytes) :
    (Spec.scheme .standard).verify pk m sig = Spec.verify pk m.toList sig := by
  rfl

open scoped ENNReal in
theorem standard_correctness : Model.Correct (Spec.scheme .standard)
    (failure := fun q => (q : ℝ≥0∞) ^ 2 / 2 ^ 436) :=
  correctness .standard

#check leanSphincs.correctness .standard
#check leanSphincs.unforgeabilityStandardUsers
#check leanSphincs.multiUserUnforgeabilityStandardSignMode

/-- info: 'leanSphincs.correctness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms leanSphincs.correctness

/-- info: 'leanSphincs.unforgeabilityStandardUsers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms leanSphincs.unforgeabilityStandardUsers

/-- info: 'leanSphincs.multiUserUnforgeabilityStandardSignMode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms leanSphincs.multiUserUnforgeabilityStandardSignMode

end Bridge
