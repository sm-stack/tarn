/-
A `for` over a range is `loopExc` of its body (`Do.lean`): `forIn_range`.

Lean's own lemmas about a range's `forIn` rest on `Classical.choice`. The
proof here is by the unfolding of the loop core runs a range with, which
core keeps private: it is reached by name, so this file is tied to the
version of Lean in `lean-toolchain`. Nothing here is trusted: a theorem
about a function with a `for` states the function as written.
-/
import Lean
import Adder.Surface.Do

namespace Adder

open Lean Elab Meta Tactic

/-- The loop of a range, private to core. -/
def rangeLoopName : Name := mkPrivateNameCore `Init.Data.Range.Basic `Std.Legacy.Range.forIn'.loop

elab "range_loop%" : term => do
  mkConstWithFreshMVarLevels rangeLoopName

/-- Rewrites the first application of the range's loop by its unfolding. -/
elab "unfold_range_loop" : tactic => do
  let some eq ← liftMetaM (getUnfoldEqnFor? rangeLoopName (nonRec := true))
    | throwError "the loop of a range has no unfolding"
  let g ← getMainGoal
  let r ← g.rewrite (← g.getType) (← mkConstWithFreshMVarLevels eq)
  let g' ← g.replaceTargetEq r.eNew r.eqProof
  replaceMainGoal (g' :: r.mvarIds)

theorem range_loop_from {ε : Type} {σ : Type u} (a n : Nat) (f : Nat → σ → Except ε (ForInStep σ)) :
    ∀ (k i : Nat) (s : σ) (_ : a ≤ i) (_ : i + k = max a n) (w₁) (w₂),
      range_loop% (m := Except ε) [a:n] (fun a _ b => f a b) s i w₁ w₂ =
        loopExc (fun r s => f (n - min r (n - a)) s) k s
  | 0, i, s, ha, h, w₁, w₂ => by
      unfold_range_loop
      have : ¬ i < n := by omega
      simp only [this, dite_false]; rfl
  | k + 1, i, s, ha, h, w₁, w₂ => by
      unfold_range_loop
      have hi : i < n := by omega
      have hn : n - min (k + 1) (n - a) = i := by omega
      simp only [hi, dite_true, loopExc, hn]
      cases hf : f i s with
      | error e => rfl
      | ok st =>
        cases st with
        | done s' => rfl
        | yield s' =>
          simp only [bind, Except.bind]
          exact range_loop_from a n f k (i + 1) s' (by omega) (by omega) _ _

/-- `for i in [0:n]` runs its body with `n`, `n - 1`, ... 1 turns left,
    and `i` is `n` less the turns left. -/
theorem forIn_range {ε : Type} {σ : Type u} (n : Nat) (s : σ) (f : Nat → σ → Except ε (ForInStep σ)) :
    forIn (m := Except ε) [0:n] s f = loopExc (fun r s => f (n - r) s) n s :=
  (range_loop_from 0 n f n 0 s (by omega) (by omega) _ _).trans
    (loopExc_min (fun r s => f (n - r) s) n n s (Nat.le_refl n))

/-- info: 'Adder.forIn_range' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms forIn_range

/-- The same with each turn told no more than `n` turns are left, which is
    so: a body may then take `n - i` for the turns left (`sub_turn`), and
    its `i` does not pass `n`. This is the form the reader reads. -/
theorem forIn_turns {ε : Type} {σ : Type u} (n : Nat) (s : σ) (f : Nat → σ → Except ε (ForInStep σ)) :
    forIn (m := Except ε) [0:n] s f = loopExc (fun r s => f (n - min r n) s) n s :=
  (forIn_range n s f).trans (loopExc_min (fun r s => f (n - r) s) n n s (Nat.le_refl n)).symm

theorem sub_turn (r n : Nat) : n - (n - min r n) = min r n :=
  Nat.sub_sub_self (Nat.min_le_right r n)

/-- info: 'Adder.forIn_turns' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms forIn_turns

/-- info: 'Adder.sub_turn' depends on axioms: [propext] -/
#guard_msgs in
#print axioms sub_turn


/-- Pure counterpart of loopExc. The count is also available to a turn
    whose index is used after an early exit test. -/
def loopId {σ : Type u} (f : Nat → σ → ForInStep σ) : Nat → σ → σ
  | 0, s => s
  | k+1, s => match f (k+1) s with
    | .done s' => s'
    | .yield s' => loopId f k s'

theorem range_loop_id_from {σ : Type u} (a n : Nat) (f : Nat → σ → Id (ForInStep σ)) :
    ∀ (k i : Nat) (s : σ) (_ : a ≤ i) (_ : i + k = max a n) (w₁) (w₂),
      range_loop% (m := Id) [a:n] (fun a _ b => f a b) s i w₁ w₂ =
        loopId (fun r s => f (n - min r (n - a)) s) k s
  | 0, i, s, ha, h, w₁, w₂ => by
      unfold_range_loop
      have : ¬ i < n := by omega
      simp only [this, dite_false]; rfl
  | k+1, i, s, ha, h, w₁, w₂ => by
      unfold_range_loop
      have hi : i < n := by omega
      have hn : n - min (k + 1) (n - a) = i := by omega
      simp only [hi, dite_true, loopId, hn]
      cases f i s with
      | done s' => rfl
      | yield s' => exact range_loop_id_from a n f k (i+1) s' (by omega) (by omega) _ _

theorem forIn_id_turns {σ : Type u} (n : Nat) (s : σ) (f : Nat → σ → Id (ForInStep σ)) :
    forIn (m := Id) [0:n] s f = loopId (fun r s => f (n - min r n) s) n s :=
  range_loop_id_from 0 n f n 0 s (by omega) (by omega) _ _

/-- A descending or empty interval has zero turns. On every actual
    turn the stop less the remaining count is the source index. -/
theorem forIn_from {ε : Type} {σ : Type u} (a n : Nat) (s : σ) (f : Nat → σ → Except ε (ForInStep σ)) :
    forIn (m := Except ε) [a:n] s f = loopExc (fun r s => f (n - min r (n - a)) s) (n - a) s :=
  range_loop_from a n f (n-a) a s (by omega) (by omega) _ _

theorem forIn_id_from {σ : Type u} (a n : Nat) (s : σ) (f : Nat → σ → Id (ForInStep σ)) :
    forIn (m := Id) [a:n] s f = loopId (fun r s => f (n - min r (n - a)) s) (n - a) s :=
  range_loop_id_from a n f (n-a) a s (by omega) (by omega) _ _

def encStep {σ τ : Type} (enc : σ → τ) : ForInStep σ → Except (List Nat) (ForInStep τ)
  | .done s => .ok (.done (enc s))
  | .yield s => .ok (.yield (enc s))

theorem loopId_link {σ τ : Type} (enc : σ → τ) (f : Nat → σ → ForInStep σ)
    (g : Nat → τ → Except (List Nat) (ForInStep τ))
    (h : ∀ r s, g r (enc s) = encStep enc (f r s)) :
    ∀ n s, loopExc g n (enc s) = .ok (enc (loopId f n s))
  | 0, s => rfl
  | n+1, s => by
    rw [loopExc, loopId, h]
    cases f (n+1) s with
    | done _ => rfl
    | yield s' => exact loopId_link enc f g h n s'

/-- Map a successful turn, leaving exceptions and the break bit unchanged. -/
def encTurn {σ τ : Type} (enc : σ → τ) : May (ForInStep σ) → May (ForInStep τ)
  | .ok step => encStep enc step
  | .error e => .error e

/-- Relate the encoded loop and its continuation at the source state.
    No inverse on arbitrary machine states is required. -/
theorem loopExc_link {σ τ β : Type} (enc : σ → τ) (f : Nat → σ → May (ForInStep σ))
    (g : Nat → τ → May (ForInStep τ))
    (h : ∀ r s, g r (enc s) = encTurn enc (f r s))
    (k : τ → May β) (l : σ → May β) (rest : ∀ s, k (enc s) = l s) :
    ∀ n s, Except.bind (loopExc g n (enc s)) k = Except.bind (loopExc f n s) l
  | 0, s => rest s
  | n+1, s => by
    rw [loopExc, loopExc, h]
    cases f (n+1) s with
    | error _ => rfl
    | ok step =>
      cases step with
      | done s' => exact rest s'
      | yield s' => exact loopExc_link enc f g h k l rest n s'

end Adder
