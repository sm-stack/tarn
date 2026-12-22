/- What a masked write does to the fields of a storage word: its own field
   reads the new value and every field beside it reads what it did. -/
import Tarn.Tx.Actions
import Tarn.Proof.Simplify

namespace Tarn.Tx
open Kernel

private theorem field_bit (s n x i : Nat) :
    (fieldOf s (2^n-1) x).testBit i = (decide (s < 256) && (decide (i < n) && x.testBit (s+i))) := by
  unfold fieldOf wand wshr
  by_cases h : s < 256
  · rw [ite_eq_left h]
    change (x / 2^s &&& (2^n-1)).testBit i = _
    rw [Nat.testBit_and,Simplify.bit_mask,← Nat.shiftRight_eq_div_pow,Nat.testBit_shiftRight]
    simp [h,Bool.and_comm]
  · rw [ite_eq_right h]
    change (0 &&& (2^n-1)).testBit i = _
    rw [Nat.testBit_and,Nat.zero_testBit,Bool.false_and]
    simp [h]

-- The library proof of this identity depends on Classical.choice as well.
private theorem rest_bit (n x i : Nat) (h : x < 2^n) :
    (2^n-1-x).testBit i = (decide (i < n) && !x.testBit i) := by
  induction i generalizing n x with
  | zero =>
    cases n with
    | zero => simp at h; subst h; rfl
    | succ n =>
      have := Nat.two_pow_pos n
      rw [Nat.pow_succ] at h
      rw [Nat.testBit_eq_decide_div_mod_eq,Nat.testBit_eq_decide_div_mod_eq,Nat.div_one,Nat.div_one,
        Nat.pow_succ,decide_eq_true (show 0 < n+1 by omega),Bool.true_and]
      by_cases odd : x % 2 = 1
      · rw [decide_eq_true odd,decide_eq_false (by omega)]; rfl
      · rw [decide_eq_false odd,decide_eq_true (by omega)]; rfl
  | succ i ih =>
    cases n with
    | zero => simp at h; subst h; simp
    | succ n =>
      rw [Nat.pow_succ] at h
      rw [Nat.testBit_succ,Nat.testBit_succ,Nat.pow_succ,
        show (2^n*2-1-x)/2 = 2^n-1-x/2 by omega,ih _ _ (by omega)]
      simp only [Nat.succ_lt_succ_iff]

private theorem ones_shift (s n : Nat) (fit : s + n ≤ 256) : (2^n-1) * 2^s < 2^256 := by
  have p : 0 < 2^s := Nat.two_pow_pos s
  have q : 0 < 2^n := Nat.two_pow_pos n
  calc (2^n-1) * 2^s < 2^n * 2^s := Nat.mul_lt_mul_of_pos_right (by omega) p
    _ = 2^(s+n) := by rw [Nat.pow_add,Nat.mul_comm]
    _ ≤ 2^256 := Nat.pow_le_pow_right (by decide) fit

private theorem with_bit {s n keep w v : Nat} (fit : s + n ≤ 256) (pos : 0 < n)
    (hk : keep = 2^256 - 1 - (2^n-1) * 2^s) (lt : v < 2^n) (j : Nat) (hj : j < 256) :
    (withField s keep w v).testBit j =
      if s ≤ j ∧ j < s + n then v.testBit (j-s) else w.testBit j := by
  have small : s < 256 := by omega
  unfold withField wand wor wshl
  rw [ite_eq_left small]
  change ((w &&& keep) ||| (v * 2^s % 2^256)).testBit j = _
  rw [Nat.testBit_or,Nat.testBit_and,Nat.testBit_mod_two_pow,← Nat.shiftLeft_eq,Nat.testBit_shiftLeft,
    hk,rest_bit _ _ _ (ones_shift s n fit),← Nat.shiftLeft_eq,Nat.testBit_shiftLeft,Simplify.bit_mask]
  by_cases a : s ≤ j
  · by_cases b : j < s + n
    · have c : j - s < n := by omega
      simp [a,b,c,hj]
    · have c : ¬ j - s < n := by omega
      have high : v.testBit (j-s) = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le lt (Nat.pow_le_pow_right (by decide) (by omega)))
      simp [a,b,c,hj,high]
  · simp [a,hj]

/-- The written field reads the value. The first hypothesis is closed for a
    declared layout, so `by decide +kernel` proves it. -/
theorem field_same {s mask keep w v : Nat} (n : Nat)
    (at_ : s + n ≤ 256 ∧ 0 < n ∧ mask = 2^n - 1 ∧ keep = 2^256 - 1 - (2^n-1) * 2^s) (lt : v < 2^n) :
    fieldOf s mask (withField s keep w v) = v := by
  obtain ⟨fit,pos,hm,hk⟩ := at_
  subst hm
  apply Nat.eq_of_testBit_eq
  intro i
  rw [field_bit]
  by_cases h : i < n
  · rw [with_bit fit pos hk lt _ (by omega)]
    simp [h,show s < 256 by omega]
  · have high : v.testBit i = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le lt (Nat.pow_le_pow_right (by decide) (by omega)))
    simp [h,high]

/-- A field that shares no bit with the written one reads what it did. -/
theorem field_other {s t mask keep w v : Nat} (n m : Nat)
    (at_ : s + n ≤ 256 ∧ 0 < n ∧ mask = 2^m - 1 ∧ keep = 2^256 - 1 - (2^n-1) * 2^s ∧
      t + m ≤ 256 ∧ (t + m ≤ s ∨ s + n ≤ t)) (lt : v < 2^n) :
    fieldOf t mask (withField s keep w v) = fieldOf t mask w := by
  obtain ⟨fit,pos,hm,hk,inside,apart⟩ := at_
  subst hm
  apply Nat.eq_of_testBit_eq
  intro i
  rw [field_bit,field_bit]
  by_cases h : i < m
  · rw [with_bit fit pos hk lt _ (by omega),ite_eq_right]
    rintro ⟨a,b⟩
    omega
  · simp [h]

/-- A masked write stays a word. -/
theorem withField_lt {s keep w v : Nat} (small : keep < 2^256) : withField s keep w v < 2^256 := by
  unfold withField
  refine Nat.or_lt_two_pow (Nat.and_lt_two_pow _ small) ?_
  unfold wshl
  split
  · exact Nat.mod_lt _ (by decide)
  · decide

end Tarn.Tx
