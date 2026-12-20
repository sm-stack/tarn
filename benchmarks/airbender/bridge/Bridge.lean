/- Substitute ArkLib batching inside the compiled raw verifier. Keep
   the call's satellite pin and all Airbender transcript operations. -/
import Statements
import Handoff
import Scalar
import Factored

open Tarn Tarn.Surface Airbender
namespace AirBridge

section
open scoped Tarn.Surface.WordOps
open State (valid cursor)
def verifyWith (batcher : Array Nat → Pure (Array Nat)) : Pure (List Nat) := Pure.withCall <| tarn_do
  unchecked do
    require! (← Pure.callValue) == 0
    require! chain == 1
    require! ((loadWord 284 >>> 248) &&& 3) == 0
    let initial ← startGkr State.zeros
    require! initial[valid] == 1
    let reduced ← compress initial
    let s ← circuit reduced
    require! s[valid] == 1
    require! s[cursor] == whirStart-8
    let batch ← batcher s
    require! batch[valid] == 1
    let result ← whir batch
    require! result[valid] == 1
    require! result[cursor] == (← Pure.calldataLength)
    require! (← terminal result) == 1
    return [loadWord 40, loadWord 72]
end

theorem entry_eq {n : ℕ} (w : Fin 14 → Whir.EvaluableWeight F n) :
    _root_.verify = verifyWith (handoffLoop (arkLoop w)) := by
  rw [← handoff_eq w]
  rfl

theorem bytecode_with_arklib_batch {n : ℕ} (w : Fin 14 → Whir.EvaluableWeight F n)
    (cd : Call) [Artifact.Pins cd.chain] :
    Runs cd Verified.code (Outcome.of (verifyWith (handoffLoop (arkLoop w)) cd)) := by
  rw [← entry_eq w]
  exact Verified.bytecode cd (Artifact.Pins.pin0 (chain := cd.chain))

/-- info: 'Verified.bytecode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Verified.bytecode

/-- info: 'AirBridge.prime' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms prime

/-- info: 'AirBridge.mul_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms mul_eq

/-- info: 'AirBridge.reduce_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms reduce_eq

/-- info: 'AirBridge.interpolate_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms interpolate_eq

/-- info: 'AirBridge.eqFactor_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms eqFactor_eq

/-- info: 'AirBridge.scalar_fold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms scalar_fold

/-- info: 'AirBridge.scalar_security' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms scalar_security

/-- info: 'Whir.FoldingRound.scalar_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Whir.FoldingRound.scalar_complete

/-- info: 'Whir.FoldingRound.scalar_claimSoundness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Whir.FoldingRound.scalar_claimSoundness

/-- info: 'Whir.FoldingRound.scalar_mcaBound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Whir.FoldingRound.scalar_mcaBound

/-- info: 'Whir.LinearClaim.holds_combine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Whir.LinearClaim.holds_combine

/-- info: 'Whir.LinearClaim.error_combine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Whir.LinearClaim.error_combine

/-- info: 'AirBridge.handoff_combine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms handoff_combine

/-- info: 'AirBridge.handoff_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms handoff_eq

/-- info: 'AirBridge.eqKernel_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms eqKernel_eq

/-- info: 'AirBridge.eqFactor_weight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms eqFactor_weight

/-- info: 'AirBridge.sumcheck_round' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sumcheck_round

/-- info: 'Sumcheck.Summand.checkedSumcheck_rbrSoundness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sumcheck.Summand.checkedSumcheck_rbrSoundness

/-- info: 'Sumcheck.Summand.zeroCheck_rbrSoundness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sumcheck.Summand.zeroCheck_rbrSoundness

/-- info: 'AirBridge.bytecode_with_arklib_batch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms bytecode_with_arklib_batch

end AirBridge
