import Tarn.Tx.Spec.Lift

namespace SpecChecks

private theorem hidden : True := True.intro

theorem visible : True := True.intro

/-- error: missing public theorem SpecChecks.visible in axioms_within -/
#guard_msgs in
axioms_within [propext, Quot.sound] for hidden

theorem extensional (x y : Prop) (h : x ↔ y) : x = y := propext h

/-- error: SpecChecks.extensional depends on propext, outside the allowed set -/
#guard_msgs in
axioms_within [Quot.sound] for visible extensional

axioms_within [propext, Quot.sound] for visible extensional

end SpecChecks
