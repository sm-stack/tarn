-- SPDX-License-Identifier: MIT
/- `sqrt` and `cbrt` of Main.lean are the roots rounded down, for every word:
   no step wraps, so the bounds of Roots.lean hold for the words too. -/
import Main
import Roots

namespace Solady
open Tarn hiding dispatch
open Tarn.Tx

/-- The size of a word that is not 0. -/
private theorem size {x : Nat} (nz : x ≠ 0) (word : x < 2^256) :
    x.log2 < 256 ∧ 2 ^ x.log2 ≤ x ∧ x < 2 ^ (x.log2 + 1) ∧ wclz x = 255 - x.log2 := by
  have n : x.log2 < 256 := (Nat.log2_lt nz).mpr word
  refine ⟨n,Nat.log2_self_le nz,Nat.lt_log2_self,?_⟩
  unfold wclz clzW
  dsimp only
  rw [show x % W = x from Nat.mod_eq_of_lt word, ite_eq_right nz]

/-! ### The square root -/

private def stepW (x z : Nat) : Nat := wshr 1 (wadd z (wdiv x z))

private def root2 (x : Nat) : Nat :=
  let z := wshl (wshr 1 (wsub 256 (wclz x))) 1
  let z := stepW x (stepW x (stepW x (stepW x (stepW x (stepW x z)))))
  wsub z (wlt (wdiv x z) z)

private theorem sqrt_eq (x : U256) : ∃ r : U256, sqrt x = pure r ∧ r.val = root2 x.val := ⟨_,rfl,rfl⟩

private theorem stepW_eq {x z : Nat} (word : x < 2^256) (low : 2 ≤ z) (high : z ≤ 2^130) :
    stepW x z = Roots.step2 x z := by
  unfold stepW Roots.step2 wshr wadd wdiv
  have := Nat.div_le_div_left (a := x) low (by decide)
  rw [ite_eq_left (by decide), ite_eq_right (by omega), Nat.mod_eq_of_lt (by omega)]

private theorem root_exists (x : Nat) : ∃ s, s * s ≤ x ∧ x < (s + 1) * (s + 1) := by
  induction x with
  | zero => exact ⟨0,by decide,by decide⟩
  | succ x ih =>
    obtain ⟨s,low,high⟩ := ih
    by_cases h : x + 1 < (s + 1) * (s + 1)
    · exact ⟨s,by omega,h⟩
    · refine ⟨s + 1,by omega,?_⟩
      have := Nat.mul_lt_mul_of_lt_of_le (show s + 1 < s + 1 + 1 by omega) (show s + 1 ≤ s + 1 + 1 by omega) (by omega)
      omega

private theorem small2 : ∀ x, x < 256 → root2 x * root2 x ≤ x ∧ x < (root2 x + 1) * (root2 x + 1) := by
  decide +kernel

private theorem root2_eq {x s : Nat} (word : x < 2^256) (large : 256 ≤ x) (low : s * s ≤ x)
    (high : x < (s + 1) * (s + 1)) : root2 x = s := by
  obtain ⟨bits,below,above,zeros⟩ := size (by omega) word
  have eight : 8 ≤ x.log2 := (Nat.le_log2 (by omega)).mpr large
  have ok := Roots.all_ok2 _ bits eight
  generalize x.log2 = n at bits below above zeros eight ok
  simp only [Roots.ok2, decide_eq_true_eq] at ok
  obtain ⟨two,least,most,h1,g1,g2,b1,b2,b3,b4,b5,done⟩ := ok
  have lo : Roots.low2 n ≤ s := Roots.mono (Nat.lt_of_le_of_lt (Nat.le_trans least below) high)
  have hi : s ≤ Roots.high2 n := Roots.mono (Nat.lt_of_le_of_lt low (Nat.lt_of_lt_of_le above most))
  have first : wshl (wshr 1 (wsub 256 (wclz x))) 1 = Roots.guess2 n := by
    rw [zeros]
    unfold Roots.guess2 wshl wshr
    rw [ite_eq_left (show 1 < 256 by decide), show wsub 256 (255 - n) / 2 ^ 1 = (n + 1) / 2 by unfold wsub; omega,
      ite_eq_left (by omega), Nat.one_mul]
    exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) (show (n + 1) / 2 ≤ 128 by omega)) (by decide))
  have pos : 0 < Roots.low2 n := by omega
  -- After each step the number is at least the root and at most so far above it.
  have s1 : Roots.step2 x (Roots.guess2 n) ≤ s + Roots.after2 n := Roots.step2_first (e := Roots.start2 n) (show 0 < Roots.guess2 n by omega) high hi
    (by unfold Roots.start2; constructor <;> omega)
  have a1 := Roots.step2_ge (show 0 < Roots.guess2 n by omega) low
  have e1 := stepW_eq word g2 (show Roots.guess2 n ≤ 2^130 by omega)
  have next {z e : Nat} (a : s ≤ z) (b : z ≤ s + e) (c : e ≤ 2^128) :
      stepW x z = Roots.step2 x z ∧ s ≤ Roots.step2 x z ∧ Roots.step2 x z ≤ s + Roots.next2 (Roots.low2 n) e :=
    ⟨stepW_eq word (by omega) (by omega),Roots.step2_ge (by omega) low,Roots.step2_next pos lo high a b⟩
  obtain ⟨e2,a2,s2⟩ := next a1 s1 b1
  obtain ⟨e3,a3,s3⟩ := next a2 s2 b2
  obtain ⟨e4,a4,s4⟩ := next a3 s3 b3
  obtain ⟨e5,a5,s5⟩ := next a4 s4 b4
  obtain ⟨e6,a6,s6⟩ := next a5 s5 b5
  rw [show Roots.next2 (Roots.low2 n) _ = 1 from done] at s6
  unfold root2
  simp only [first, e1, e2, e3, e4, e5, e6]
  generalize Roots.step2 x _ = z at a6 s6 ⊢
  unfold wsub wlt wdiv
  rw [ite_eq_right (show z ≠ 0 by omega)]
  have : z = s ∨ z = s + 1 := by omega
  rcases this with rfl | rfl
  · rw [ite_eq_right (Nat.not_lt.mpr ((Nat.le_div_iff_mul_le (by omega)).mpr low))]
    omega
  · rw [ite_eq_left ((Nat.div_lt_iff_lt_mul (by omega)).mpr high)]
    omega

/-- `sqrt` never reverts and returns the greatest number whose square is no
    more than `x`. -/
theorem sqrt_exact (x : U256) :
    ∃ r : U256, sqrt x = pure r ∧ r.val * r.val ≤ x.val ∧ x.val < (r.val + 1) * (r.val + 1) := by
  obtain ⟨r,run,eq⟩ := sqrt_eq x
  refine ⟨r,run,?_⟩
  rw [eq]
  by_cases h : x.val < 256
  · exact small2 _ h
  · obtain ⟨s,low,high⟩ := root_exists x.val
    rw [root2_eq x.bound (by omega) low high]
    exact ⟨low,high⟩

/-! ### The cube root -/

private def stepW3 (x z : Nat) : Nat := wdiv (wadd (wadd (wdiv x (wmul z z)) z) z) 3

private def root3 (x : Nat) : Nat :=
  let b := wsub 257 (wclz x)
  let z := wshr 7 (wshl (wdiv b 3) (wadd 90 (wmul 26 (wmod b 3))))
  let z := stepW3 x (stepW3 x (stepW3 x (stepW3 x (stepW3 x z))))
  wsub z (wlt (wdiv x (wmul z z)) z)

private theorem cbrt_eq (x : U256) : ∃ r : U256, cbrt x = pure r ∧ r.val = root3 x.val := ⟨_,rfl,rfl⟩

private theorem square_small {z : Nat} (high : z ≤ 2^90) : z * z < 2^256 :=
  Nat.lt_of_le_of_lt (Nat.mul_le_mul high high) (by decide)

private theorem stepW3_eq {x z : Nat} (word : x < 2^256) (low : 2 ≤ z) (high : z ≤ 2^90) :
    stepW3 x z = Roots.step3 x z := by
  unfold stepW3 Roots.step3 wadd wdiv wmul
  have four := Nat.mul_le_mul low low
  have := Nat.div_le_div_left (a := x) four (by decide)
  rw [Nat.mod_eq_of_lt (square_small high), ite_eq_right (show ¬ z * z = 0 by omega), ite_eq_right (by decide),
    Nat.mod_eq_of_lt (show x / (z * z) + z < 2^256 by omega), Nat.mod_eq_of_lt (by omega)]

private theorem root3_exists (x : Nat) : ∃ s, s * s * s ≤ x ∧ x < (s + 1) * (s + 1) * (s + 1) := by
  induction x with
  | zero => exact ⟨0,by decide,by decide⟩
  | succ x ih =>
    obtain ⟨s,low,high⟩ := ih
    by_cases h : x + 1 < (s + 1) * (s + 1) * (s + 1)
    · exact ⟨s,by omega,h⟩
    · refine ⟨s + 1,by omega,?_⟩
      have sq := Nat.mul_le_mul (show s + 1 ≤ s + 1 + 1 by omega) (show s + 1 ≤ s + 1 + 1 by omega)
      have := Nat.mul_lt_mul_of_le_of_lt sq (show s + 1 < s + 1 + 1 by omega) (Nat.mul_pos (by omega) (by omega))
      omega

private theorem small3 : ∀ x, x < 512 →
    root3 x * root3 x * root3 x ≤ x ∧ x < (root3 x + 1) * (root3 x + 1) * (root3 x + 1) := by
  decide +kernel

private theorem root3_eq {x s : Nat} (word : x < 2^256) (large : 512 ≤ x) (low : s * s * s ≤ x)
    (high : x < (s + 1) * (s + 1) * (s + 1)) : root3 x = s := by
  obtain ⟨bits,below,above,zeros⟩ := size (by omega) word
  have nine : 9 ≤ x.log2 := (Nat.le_log2 (by omega)).mpr large
  have ok := Roots.all_ok3 _ bits nine
  generalize x.log2 = n at bits below above zeros nine ok
  simp only [Roots.ok3, decide_eq_true_eq] at ok
  obtain ⟨four,least,most,h1,g1,g2,b1,b2,b3,b4,done⟩ := ok
  have lo : Roots.low3 n ≤ s := Roots.mono3 (Nat.lt_of_le_of_lt (Nat.le_trans least below) high)
  have hi : s ≤ Roots.high3 n := Roots.mono3 (Nat.lt_of_le_of_lt low (Nat.lt_of_lt_of_le above most))
  have first : wshr 7 (wshl (wdiv (wsub 257 (wclz x)) 3) (wadd 90 (wmul 26 (wmod (wsub 257 (wclz x)) 3)))) = Roots.guess3 n := by
    rw [zeros, show wsub 257 (255 - n) = n + 2 by unfold wsub; omega]
    show wshl ((n + 2) / 3) ((90 + 26 * ((n + 2) % 3) % 2^256) % 2^256) / 2^7 = _
    unfold Roots.guess3 wshl
    rw [ite_eq_left (show (n + 2) / 3 < 256 by omega)]
    have p : 2 ^ ((n + 2) / 3) ≤ 2 ^ 86 := Nat.pow_le_pow_right (by decide) (by omega)
    have c : (90 + 26 * ((n + 2) % 3) % 2^256) % 2^256 = (n + 2) % 3 * 26 + 90 := by omega
    rw [c, Nat.mod_eq_of_lt]
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul (show (n + 2) % 3 * 26 + 90 ≤ 142 by omega) p) (by decide)
  have s1 : Roots.step3 x (Roots.guess3 n) ≤ s + Roots.after3 n := Roots.step3_first (e := Roots.start3 n) (show 0 < Roots.guess3 n by omega) high hi
    (by unfold Roots.start3; constructor <;> omega)
  have a1 := Roots.step3_ge (show 0 < Roots.guess3 n by omega) low
  have e1 := stepW3_eq word g2 (show Roots.guess3 n ≤ 2^90 by omega)
  have next {z e : Nat} (a : s ≤ z) (b : z ≤ s + e) (c : e ≤ 2^88) :
      stepW3 x z = Roots.step3 x z ∧ s ≤ Roots.step3 x z ∧ Roots.step3 x z ≤ s + Roots.next3 (Roots.low3 n) e :=
    ⟨stepW3_eq word (by omega) (by omega),Roots.step3_ge (by omega) low,Roots.step3_next (by omega) lo high a b⟩
  obtain ⟨e2,a2,s2⟩ := next a1 s1 b1
  obtain ⟨e3,a3,s3⟩ := next a2 s2 b2
  obtain ⟨e4,a4,s4⟩ := next a3 s3 b3
  obtain ⟨e5,a5,s5⟩ := next a4 s4 b4
  rw [show Roots.next3 (Roots.low3 n) _ = 1 from done] at s5
  unfold root3
  simp only [first, e1, e2, e3, e4, e5]
  generalize Roots.step3 x _ = z at a5 s5 ⊢
  unfold wsub wlt wdiv wmul
  have nz : 0 < z * z := Nat.mul_pos (by omega) (by omega)
  rw [Nat.mod_eq_of_lt (square_small (show z ≤ 2^90 by omega)), ite_eq_right (show ¬ z * z = 0 by omega)]
  have : z = s ∨ z = s + 1 := by omega
  rcases this with rfl | rfl
  · rw [ite_eq_right (Nat.not_lt.mpr ((Nat.le_div_iff_mul_le nz).mpr (by rw [← Nat.mul_assoc]; exact low)))]
    omega
  · rw [ite_eq_left ((Nat.div_lt_iff_lt_mul nz).mpr (by rw [← Nat.mul_assoc]; exact high))]
    omega

/-- `cbrt` never reverts and returns the greatest number whose cube is no
    more than `x`. -/
theorem cbrt_exact (x : U256) :
    ∃ r : U256, cbrt x = pure r ∧ r.val * r.val * r.val ≤ x.val ∧ x.val < (r.val + 1) * (r.val + 1) * (r.val + 1) := by
  obtain ⟨r,run,eq⟩ := cbrt_eq x
  refine ⟨r,run,?_⟩
  rw [eq]
  by_cases h : x.val < 512
  · exact small3 _ h
  · obtain ⟨s,low,high⟩ := root3_exists x.val
    rw [root3_eq x.bound (by omega) low high]
    exact ⟨low,high⟩

/-- info: 'Solady.sqrt_exact' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms sqrt_exact

/-- info: 'Solady.cbrt_exact' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms cbrt_exact

end Solady
