-- SPDX-License-Identifier: MIT
/- That the two quotients of Main.lean are exact: each is the quotient of the
   whole product, rounded down or up, and each reverts where that is no word or
   the divisor is 0, and nowhere else. The number theory is in WideProof.lean,
   and fixed-point proves the same of its own functions. -/
import Main
import WideProof

namespace Solady
open Tarn hiding dispatch
open Tarn.Tx

private theorem same_word {x y : Nat} {hx : x < 2^256} {hy : y < 2^256} (e : x = y) :
    (pure (⟨x,hx⟩ : U256) : Query U256) = pure ⟨y,hy⟩ := by subst e; rfl

/-- A `throw` under an `if` ends the function, -/
private theorem stop {α β : Type} {c : Prop} [Decidable c] {e : List Nat} {k : β → Query α} {rest : Query α} (h : c) :
    (if c then (throw e : Query β) >>= k else rest) = throw e := (ite_eq_left h).trans rfl

/-- `quotient` returns the quotient of the whole product rounded down, if the
    divisor is not 0 and the quotient is a word. Otherwise it reverts with
    `FullMulDivFailed()`. -/
theorem quotient_exact (x y d : U256) : quotient x y d =
    if h : d.val ≠ 0 ∧ x.val * y.val / d.val < 2^256 then pure ⟨x.val * y.val / d.val,h.2⟩
    else throw FullMulDivFailed := by
  unfold quotient
  by_cases easy : (mul (or (iszero x) (eq (div (mul x y) x) y)) d).val ≠ 0
  · obtain ⟨small,nz⟩ := (fits_iff x y d).mp easy
    have lt := Nat.lt_of_le_of_lt (Nat.div_le_self (x.val * y.val) d.val) small
    rw [dite_eq_left ⟨nz,lt⟩]
    refine (ite_eq_left fun h => easy (val_eq.mp h)).trans (same_word ?_)
    show wdiv (wmul x.val y.val) d.val = _
    unfold wdiv wmul
    rw [ite_eq_right nz, Nat.mod_eq_of_lt small]
  · refine (ite_eq_right fun h => easy fun e => h (val_eq.mpr e)).trans ?_
    have top : (sub (mulmod x y U256.max) (add (mul x y) (lt (mulmod x y U256.max) (mul x y)))).val = x.val * y.val / 2^256 :=
      high_eq x.bound y.bound
    by_cases fits : x.val * y.val / 2^256 < d.val
    · have below : sub (mulmod x y U256.max) (add (mul x y) (lt (mulmod x y U256.max) (mul x y))) < d :=
        Nat.lt_of_le_of_lt (Nat.le_of_eq top) fits
      refine (ite_eq_right (not_not_intro below)).trans ?_
      have pos : 0 < d.val := by omega
      have small := quotient_lt pos fits
      rw [dite_eq_left ⟨Nat.ne_of_gt pos,small⟩]
      have odd := odd_part pos d.bound
      have eq := exact_eq pos d.bound fits (inverse odd)
      have rem : wmulmod x.val y.val d.val = x.val * y.val % d.val := ite_eq_right (Nat.ne_of_gt pos)
      refine same_word (Eq.trans ?_ eq)
      rw [← rem, ← top]
      show wmul (wor (wmul _ _) _) (refined _ (refined _ (refined _ (refined _ (refined _ (refined _ (wxor 2 (wmul 3 _)))))))) = _
      rw [show ∀ a b, wor a b = wor b a from Nat.or_comm, show ∀ a, wxor 2 a = wxor a 2 from fun a => Nat.xor_comm 2 a]
      rfl
    · rw [dite_eq_right]
      · exact stop fun h => fits (Nat.lt_of_le_of_lt (Nat.le_of_eq top.symm) h)
      intro h
      have pos : 0 < d.val := Nat.pos_of_ne_zero h.1
      have lt := (Nat.div_lt_iff_lt_mul pos).mp h.2
      have := (Nat.le_div_iff_mul_le (by decide)).mp (Nat.le_of_not_lt fits)
      rw [Nat.mul_comm] at this
      omega

/-- `quotientUp` is the same, rounded up. -/
theorem quotientUp_exact (x y d : U256) : quotientUp x y d =
    if h : d.val ≠ 0 ∧ (x.val * y.val + (d.val - 1)) / d.val < 2^256 then
      pure ⟨(x.val * y.val + (d.val - 1)) / d.val,h.2⟩
    else throw FullMulDivFailed := by
  unfold quotientUp
  rw [quotient_exact]
  by_cases z : d.val = 0
  · rw [dite_eq_right fun h => h.1 z, dite_eq_right fun h => h.1 z]
    rfl
  have up := ceil (n := x.val * y.val) (Nat.pos_of_ne_zero z)
  have rem : (mulmod x y d).val = x.val * y.val % d.val := ite_eq_right z
  by_cases small : x.val * y.val / d.val < 2^256
  · rw [dite_eq_left ⟨z,small⟩]
    refine (show _ = _ from rfl : _ = _).trans ?_
    by_cases whole : x.val * y.val % d.val = 0
    · rw [ite_eq_left whole, Nat.add_zero] at up
      refine (ite_eq_left (val_eq.mpr (rem.trans whole))).trans ?_
      rw [dite_eq_left ⟨z,up ▸ small⟩]
      exact same_word up.symm
    · rw [ite_eq_right whole] at up
      refine (ite_eq_right fun h => whole (rem.symm.trans (val_eq.mp h))).trans ?_
      by_cases next : x.val * y.val / d.val + 1 < 2^256
      · rw [dite_eq_left ⟨z,up ▸ next⟩]
        have eq : wadd (x.val * y.val / d.val) 1 = x.val * y.val / d.val + 1 := Nat.mod_eq_of_lt next
        refine (ite_eq_right fun h => ?_).trans (same_word (eq.trans up.symm))
        exact absurd (eq.symm.trans (val_eq.mp h)) (Nat.succ_ne_zero _)
      · rw [dite_eq_right fun h => next (up ▸ h.2)]
        refine stop (val_eq.mpr ?_)
        show (x.val * y.val / d.val + 1) % 2^256 = 0
        omega
  · rw [dite_eq_right fun h => small h.2, dite_eq_right fun h => small (Nat.lt_of_le_of_lt (up ▸ Nat.le_add_right ..) h.2)]
    rfl
/-- info: 'Solady.quotient_exact' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms quotient_exact

/-- info: 'Solady.quotientUp_exact' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms quotientUp_exact

end Solady
