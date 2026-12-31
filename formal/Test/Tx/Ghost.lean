/- `Tx/Ghost` on a source that measures what a call used. Without a history
   the claim is false, under `GasBound` it holds. A third reading tells
   `GasBound` from `GasFalls`. -/
import Tarn.Tx.GhostProof
import Tarn.Tx.Rules

namespace GhostTest
open Tarn Tarn.Tx

/-- What two readings differ by. -/
def fell (before after : Nat) : Tx (List Nat) := do
  Core.req (decide (after ≤ before)) [1]
  pure [before - after]

/-- The gas that a call used, or a revert if the difference underflows. -/
def used : Tx (List Nat) := do
  let before ← gas
  let _ ← static 7 before []
  let after ← gas
  fell before after

def Returns : Resolved → Prop
  | .returns .. => True
  | _ => False

variable (cd : TxCall) (s : Own)

private theorem fits {a b : Nat} (ha : a < W) (hb : b < W) (h : a ≤ b) : a % W ≤ b % W := by
  rwa [Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb]

private theorem falls {a b : Nat} : fell b a cd s = if a ≤ b then .pure [b - a] s else .reverts [1] := by
  unfold fell Core.req
  by_cases h : a ≤ b
  · rw [ite_eq_left h,decide_eq_true h]; rfl
  · rw [ite_eq_right h,decide_eq_false h]; rfl

theorem used_returns : Run.wpAlong GasBound none (used cd s) Returns := by
  intro first ok _ _ last bound
  change Run.wpAlong _ _ (fell (first % W) (last % W) cd s) _
  rw [falls,ite_eq_left (fits bound.1 ok.1 (bound.2 first rfl))]
  trivial

/-- On Osaka's own tracker, beside an assumption without a history. -/
example : Run.wpAlong ((Tracked.of (Locked 0)).both GasFalls) ((),none) (used cd s) fun x =>
    True ∧ Returns x := by
  refine Run.wpAlong_both (Run.wp_iff_wpAlong.mp ?_) (Run.wpAlong_falls (used_returns cd s))
  exact Run.wp_mono (allowed := fun _ _ _ => True) (fun _ _ _ _ => trivial) (fun _ _ => trivial)
    (r := used cd s) (post := fun _ => True) (by
      intro first _ _ _ last _
      change Run.wp _ (fell (first % W) (last % W) cd s) _
      rw [falls]; split <;> trivial)

/-- `Allowed` cannot say it: gas that rises refutes the claim. -/
example : ¬ Run.wp (fun _ _ _ => True) (used cd s) Returns := fun h => by
  have h : Run.wp _ (fell 0 1 cd s) _ := h (0 : Nat) trivial (true,[]) trivial (1 : Nat) trivial
  rw [falls] at h
  exact h

/-- Three readings, of which the last two are compared. -/
def later : Tx (List Nat) := do
  let _ ← gas
  let before ← gas
  let after ← gas
  fell before after

theorem later_returns : Run.wpAlong GasFalls none (later cd s) Returns := by
  intro _ _ second ok third bound
  change Run.wpAlong _ _ (fell (second % W) (third % W) cd s) _
  rw [falls,ite_eq_left (fits bound.1 ok.1 (bound.2 second rfl))]
  trivial

/-- The readings 9, 3 and 5 pass the bound, as a refill allows. -/
example : ¬ Run.wpAlong GasBound none (later cd s) Returns := fun h => by
  have under {a : Nat} (le : a ≤ 9) : ∀ first, some 9 = some first → a ≤ first := fun _ e => Option.some.inj e ▸ le
  have h : Run.wpAlong _ _ (fell 3 5 cd s) _ :=
    h (9 : Nat) ⟨by decide,fun _ e => nomatch e⟩ (3 : Nat) ⟨by decide,under (by decide)⟩
      (5 : Nat) ⟨by decide,under (by decide)⟩
  rw [falls] at h
  exact h

/-- info: 'GhostTest.used_returns' depends on axioms: [propext] -/
#guard_msgs in #print axioms used_returns

/-- info: 'Tarn.Tx.Run.wp_iff_wpAlong' does not depend on any axioms -/
#guard_msgs in #print axioms Run.wp_iff_wpAlong
end GhostTest
