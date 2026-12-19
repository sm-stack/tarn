/- Match the delayed reduction and successive powers in the handoff loop. -/
import Arithmetic
import Ark

open Airbender Whir
namespace AirBridge

-- These are precisely the reads in handoff after writing gamma[i].
open Tarn (wadd wmul)
open Tarn.Surface.StdDo (uncheckedRead)
def columnValue (s : Array ℕ) (i : ℕ) : ℕ :=
  let j := wmul 8 i
  let x := uncheckedRead s (State.point 22)
  let y := uncheckedRead s (State.point 23)
  let w := fun k => uncheckedRead s (wadd j k)
  let u := interpolate y (interpolate x (uncheckedRead s j) (w 1)) (interpolate x (w 2) (w 3))
  let v := interpolate y (interpolate x (w 4) (w 5)) (interpolate x (w 6) (w 7))
  interpolate (uncheckedRead s (State.point 24)) u v

-- Separate the gamma writes from accumulation, preserving their order.
def prefixState (s : Array ℕ) (r : ℕ) : ℕ → Array ℕ × ℕ
  | 0 => (s, 1)
  | i+1 =>
    let (t, coeff) := prefixState s r i
    (t.set! (Oracle.gamma i) coeff, mul coeff r)

def valueAt (s : Array ℕ) (r i : ℕ) := columnValue (prefixState s r (i+1)).1 i

def accumulator (s : Array ℕ) (r : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => batchStep (accumulator s r i) (prefixState s r i).2 (valueAt s r i)

theorem coefficient_eq (s : Array ℕ) (r i : ℕ) :
    ((prefixState s r i).2 : F) = (r : F)^i := by
  induction i with
  | zero => simp [prefixState]
  | succ i ih => simp only [prefixState, mul_eq, ih, pow_succ]

theorem accumulator_eq (s : Array ℕ) (r k : ℕ) (hk : k ≤ 14) :
    accumulator s r k ≤ k*p ∧
    (accumulator s r k : F) = ∑ i ∈ Finset.range k, (r : F)^i * valueAt s r i := by
  induction k with
  | zero => simp [accumulator]
  | succ k ih =>
    obtain ⟨bound, eq⟩ := ih (by omega)
    have h := mul_lt (prefixState s r k).2 (valueAt s r k)
    have small : accumulator s r k + mul (prefixState s r k).2 (valueAt s r k) < 2^256 := by
      unfold p at *
      omega
    have step (a b c : ℕ) : batchStep a b c = wadd a (mul b c) := rfl
    rw [accumulator, step, Tarn.wadd, Nat.mod_eq_of_lt small,
      Nat.cast_add, eq, mul_eq, coefficient_eq, Finset.sum_range_succ]
    exact ⟨by rw [Nat.succ_mul]; omega, rfl⟩

def powers (r : ℕ) (i : Fin 14) : F := (r : F)^i.val

-- Weights are arbitrary. Only the claim values enter the accumulator.
def claims {n : ℕ} (s : Array ℕ) (r : ℕ) (w : Fin 14 → EvaluableWeight F n)
    (i : Fin 14) : LinearClaim F n := ⟨w i, valueAt s r i⟩

theorem handoff_combine {n : ℕ} (s : Array ℕ) (r : ℕ) (w : Fin 14 → EvaluableWeight F n) :
    (reduce (accumulator s r 14) : F) =
      (LinearClaim.combine (powers r) (claims s r w)).value := by
  rw [reduce_eq, (accumulator_eq s r 14 le_rfl).2, ← Fin.sum_univ_eq_sum_range]
  rfl

theorem handoff_error {n : ℕ} (s : Array ℕ) (r : ℕ) (w : Fin 14 → EvaluableWeight F n)
    (m : Fin (2^n) → F) :
    (LinearClaim.combine (powers r) (claims s r w)).weight.inner m -
      (reduce (accumulator s r 14) : F) =
      ∑ i, powers r i * (claims s r w i).error m := by
  rw [handoff_combine s r w]
  exact LinearClaim.error_combine _ _ _

theorem handoff_holds {n : ℕ} (s : Array ℕ) (r : ℕ) (w : Fin 14 → EvaluableWeight F n)
    (m : Fin (2^n) → F) (h : ∀ i, (claims s r w i).Holds m) :
    (LinearClaim.combine (powers r) (claims s r w)).weight.inner m =
      (reduce (accumulator s r 14) : F) := by
  rw [handoff_combine s r w]
  exact LinearClaim.holds_combine _ _ _ h

end AirBridge
