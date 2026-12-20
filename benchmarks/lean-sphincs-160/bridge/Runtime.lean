import Statements
import Bridge.ABI

namespace Bridge
set_option maxRecDepth 131072 in
set_option maxHeartbeats 64000000 in
theorem runtime_local :
    Verified.code.length = 24558 ∧ Osaka.callFree true Verified.code 0 = true := by
  decide +kernel

namespace Fusaka

-- Extract just the numeric literal. The equality below checks all bytes
-- independently of this elaborator and the generated serializer.
open Lean Meta Elab Tactic in
def runtimeNumber : Nat := by
  run_tac
    let info ← getConstInfo ``Verified.code
    let some body := info.value? | throwError "missing runtime definition"
    let some n ← getNatValue? body.getAppArgs.back! | throwError "expected a runtime literal"
    closeMainGoalUsing `runtimeNumber fun _ _ => pure (mkRawNatLit n)

@[irreducible] def runtime : List Nat :=
  (List.range 24558).reverse.map fun i => (runtimeNumber >>> (8*i)) % 256

set_option maxRecDepth 131072 in
set_option maxHeartbeats 32000000 in
theorem runtime_eq : Verified.code = runtime := by
  decide +kernel

/-- info: 'Bridge.runtime_local' does not depend on any axioms -/
#guard_msgs in
#print axioms runtime_local

/-- info: 'Bridge.Fusaka.runtime_eq' does not depend on any axioms -/
#guard_msgs in
#print axioms runtime_eq

end Fusaka
end Bridge
