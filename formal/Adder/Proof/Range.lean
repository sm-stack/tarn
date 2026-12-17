module
public import Init
import all Init.Data.Range.Basic

namespace Adder.Read

-- The general range-to-list theorem uses Classical.choice. Unfold just the
-- unit-step Id loop to keep the bytecode proof within the audited axioms.
public theorem range_fold {α : Type} (lo hi : Nat) (init : α) (step : Nat → α → α) :
    forIn (m := Id) [lo:hi] init (fun i a => ForInStep.yield (step i a)) =
    (List.range' lo (hi-lo)).foldl (fun a i => step i a) init := by
  suffices ∀ (k i : Nat) (a : α) (h : lo ≤ i) (_ : i + k = max lo hi) (w),
      Std.Legacy.Range.forIn'.loop (m := Id) [lo:hi]
        (fun j _ b => ForInStep.yield (step j b)) a i w h =
      (List.range' i k).foldl (fun b j => step j b) a from
    this (hi-lo) lo init (by omega) (by omega) (by simp)
  intro k
  induction k with
  | zero =>
    intro i a h he w
    rw [Std.Legacy.Range.forIn'.loop]
    simp only [show ¬ i < hi by omega, dite_false]
    rfl
  | succ k ih =>
    intro i a h he w
    rw [Std.Legacy.Range.forIn'.loop, List.range'_succ, List.foldl_cons]
    simp only [show i < hi by omega, dite_true]
    exact ih (i+1) (step i a) (by omega) (by omega) _
end Adder.Read
