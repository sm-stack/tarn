/- Comparisons of typed words and erasure of calldata folds. -/
import Tarn.Surface.Types

namespace Tarn

namespace IntN

variable {bits : Nat}

theorem ltVal (x y : IntN bits) : x < y ↔ sltW x.val y.val ≠ 0 := Iff.rfl
theorem leVal (x y : IntN bits) : x ≤ y ↔ sltW y.val x.val = 0 := Iff.rfl
theorem gtVal (x y : IntN bits) : x > y ↔ sltW y.val x.val ≠ 0 := Iff.rfl
theorem geVal (x y : IntN bits) : x ≥ y ↔ sltW x.val y.val = 0 := Iff.rfl
theorem flag (x y : IntN bits) : (x == y).toNat = weq x.val y.val := by
  change (decide (x.val = y.val)).toNat = _
  by_cases h : x.val = y.val <;> simp [weq, h]

end IntN

namespace Word256
variable {d : Domain}

theorem leVal (a b : Word256 d) : (a ≤ b) ↔ a.val ≤ b.val := Iff.rfl
theorem gtVal (a b : Word256 d) : (a > b) ↔ b.val < a.val := Iff.rfl
theorem geVal (a b : Word256 d) : (a ≥ b) ↔ b.val ≤ a.val := Iff.rfl

theorem flag (a b : Word256 d) : (a == b).toNat = weq a.val b.val := by
  change (decide (a.val = b.val)).toNat = _
  by_cases h : a.val = b.val <;> simp [weq, h]
theorem valIf (p : Prop) [Decidable p] (a b : Word256 d) :
    (if p then a else b).val = if p then a.val else b.val := by split <;> rfl

end Word256

namespace CallArray
variable {d : Domain} [CallCtx]

theorem erase (xs : CallArray (Word256 d)) (init : Word256 d)
    (step : Word256 d → Word256 d → Word256 d) (raw : Nat → Nat → Nat)
    (h : ∀ a b, (step a b).val = raw a.val b.val) :
    (xs.foldl init step).val = foldWords currentCall xs.len xs.off init.val raw := by
  obtain ⟨off,n⟩ := xs
  unfold foldl foldWords
  induction n generalizing init off with
  | zero => rfl
  | succ n ih =>
    simp only [iterate]
    have hi := ih (step init (Word256.read currentCall off)) (wadd off 32)
    rw [h] at hi
    exact hi
end CallArray
end Tarn
