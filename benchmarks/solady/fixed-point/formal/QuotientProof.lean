-- SPDX-License-Identifier: MIT
/- That the products and quotients of Main.lean are exact: each is the quotient
   of the whole product, rounded as its name says, and each reverts where that
   is no word or the divisor is 0, and nowhere else. The number theory is
   in WideProof.lean. -/
import Main
import WideProof

namespace Solady
open Tarn hiding dispatch
open Tarn.Tx

/-! ### The functions -/

private theorem same_word {x y : Nat} {hx : x < 2^256} {hy : y < 2^256} (e : x = y) :
    (pure (⟨x,hx⟩ : U256) : Tx U256) = pure ⟨y,hy⟩ := by subst e; rfl

/-- A `throw` under an `if` ends the function, -/
private theorem stop {α β : Type} {c : Prop} [Decidable c] {e : List Nat} {k : β → Tx α} {rest : Tx α} (h : c) :
    (if c then (throw e : Tx β) >>= k else rest) = throw e := (ite_eq_left h).trans rfl

/-- `fullMulDiv` returns the quotient of the whole product rounded down, if
    the divisor is not 0 and the quotient is a word. Otherwise it reverts with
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
    have top : (sub (mulmod x y MAX) (add (mul x y) (lt (mulmod x y MAX) (mul x y)))).val = x.val * y.val / 2^256 :=
      high_eq x.bound y.bound
    by_cases fits : x.val * y.val / 2^256 < d.val
    · have below : sub (mulmod x y MAX) (add (mul x y) (lt (mulmod x y MAX) (mul x y))) < d :=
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

theorem fullMulDiv_exact (x y d : U256) : fullMulDiv x y d =
    if h : d.val ≠ 0 ∧ x.val * y.val / d.val < 2^256 then pure ⟨x.val * y.val / d.val,h.2⟩
    else throw FullMulDivFailed := quotient_exact x y d

/-- `fullMulDivUp` is the same, rounded up. -/
theorem fullMulDivUp_exact (x y d : U256) : fullMulDivUp x y d =
    if h : d.val ≠ 0 ∧ (x.val * y.val + (d.val - 1)) / d.val < 2^256 then
      pure ⟨(x.val * y.val + (d.val - 1)) / d.val,h.2⟩
    else throw FullMulDivFailed := by
  unfold fullMulDivUp
  rw [quotient_exact]
  by_cases z : d.val = 0
  · rw [dite_eq_right fun h => h.1 z, dite_eq_right fun h => h.1 z]
    rfl
  have up := ceil (n := x.val * y.val) (Nat.pos_of_ne_zero z)
  have rem : (mulmod x y d).val = x.val * y.val % d.val := ite_eq_right z
  by_cases small : x.val * y.val / d.val < 2^256
  · rw [dite_eq_left ⟨z,small⟩]
    refine (Tx.pure_bind _ _).trans ?_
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

/-! ### 18 decimals -/

private theorem most_iff {x y : Nat} (pos : 0 < y) : x ≤ (2^256 - 1) / y ↔ x * y < 2^256 := by
  rw [Nat.le_div_iff_mul_le pos]
  exact ⟨fun h => by omega,fun h => by omega⟩

/-- `mulWad` returns `x * y / 10^18` rounded down, if the product is a word.
    Otherwise it reverts with `MulWadFailed()`. -/
theorem mulWad_exact (x y : U256) : mulWad x y =
    if h : x.val * y.val < 2^256 then
      pure ⟨x.val * y.val / 10^18,Nat.lt_of_le_of_lt (Nat.div_le_self ..) h⟩
    else throw MulWadFailed := by
  unfold mulWad
  have limit (z : y.val ≠ 0) : div MAX y < x ↔ ¬ x.val * y.val < 2^256 := by
    have : (div MAX y).val = (2^256 - 1) / y.val := ite_eq_right z
    show (div MAX y).val < x.val ↔ _
    rw [this, ← most_iff (Nat.pos_of_ne_zero z), Nat.not_le]
  by_cases small : x.val * y.val < 2^256
  · rw [dite_eq_left small]
    have done : (pure (div (mul x y) WAD) : Tx U256) =
        pure ⟨x.val * y.val / 10^18,Nat.lt_of_le_of_lt (Nat.div_le_self ..) small⟩ := same_word (by
      show wmul x.val y.val / 10^18 = _
      unfold wmul
      rw [Nat.mod_eq_of_lt small])
    by_cases z : y.val = 0
    · by_cases c : div MAX y < x
      · exact ((ite_eq_left c).trans (ite_eq_right fun h => h (val_eq.mpr z))).trans done
      · exact (ite_eq_right c).trans done
    · exact (ite_eq_right fun h => (limit z).mp h small).trans done
  · rw [dite_eq_right small]
    have z : y.val ≠ 0 := fun z => small (by rw [z, Nat.mul_zero]; decide)
    exact (ite_eq_left ((limit z).mpr small)).trans (stop fun h => z (val_eq.mp h))

/-- `mulWadUp` is the same, rounded up. -/
theorem mulWadUp_exact (x y : U256) : mulWadUp x y =
    if h : x.val * y.val < 2^256 then
      pure ⟨(x.val * y.val + (10^18 - 1)) / 10^18,by omega⟩
    else throw MulWadFailed := by
  unfold mulWadUp
  have back (z : y.val ≠ 0) : div (mul x y) y = x ↔ x.val * y.val < 2^256 := by
    have : (div (mul x y) y).val = x.val * y.val % 2^256 / y.val := ite_eq_right z
    rw [val_eq, this]
    constructor
    · intro h
      have := Nat.div_mul_le_self (x.val * y.val % 2^256) y.val
      rw [h] at this
      have := Nat.mod_lt (x.val * y.val) (show 0 < 2^256 by decide)
      omega
    · intro h
      rw [Nat.mod_eq_of_lt h, Nat.mul_div_cancel _ (Nat.pos_of_ne_zero z)]
  by_cases small : x.val * y.val < 2^256
  · rw [dite_eq_left small]
    have done : (pure (add (iszero (iszero (mod (mul x y) WAD))) (div (mul x y) WAD)) : Tx U256) =
        pure ⟨(x.val * y.val + (10^18 - 1)) / 10^18,by omega⟩ := same_word (by
      show wadd (wiszero (wiszero (wmul x.val y.val % 10^18))) (wmul x.val y.val / 10^18) = _
      unfold wmul
      rw [Nat.mod_eq_of_lt small]
      exact ceil_word (by decide) (by omega))
    by_cases z : y.val = 0
    · by_cases c : div (mul x y) y = x
      · exact (ite_eq_right fun h => h c).trans done
      · exact ((ite_eq_left c).trans (ite_eq_right fun h => h (val_eq.mpr z))).trans done
    · exact (ite_eq_right fun h => h ((back z).mpr small)).trans done
  · rw [dite_eq_right small]
    have z : y.val ≠ 0 := fun z => small (by rw [z, Nat.mul_zero]; decide)
    exact (ite_eq_left fun h => small ((back z).mp h)).trans (stop fun h => z (val_eq.mp h))

private theorem wad_test (x y : U256) :
    mul y (lt x (add 1 (div MAX WAD))) = 0 ↔ ¬ (y.val ≠ 0 ∧ x.val * 10^18 < 2^256) := by
  have most : (2^256 - 1) / 10^18 + 1 = (add 1 (div MAX WAD)).val := by decide
  rw [val_eq]
  show wmul y.val (wlt x.val (add 1 (div MAX WAD)).val) = 0 ↔ _
  rw [← most, ← most_iff (by decide)]
  have hy := y.bound
  unfold wmul wlt
  by_cases c : x.val < (2^256 - 1) / 10^18 + 1
  · rw [ite_eq_left c, Nat.mul_one, Nat.mod_eq_of_lt hy]
    exact ⟨fun z h => h.1 z,fun h => Decidable.byContradiction fun z => h ⟨z,Nat.le_of_lt_succ c⟩⟩
  · rw [ite_eq_right c]
    exact ⟨fun _ h => c (Nat.lt_succ_of_le h.2),fun _ => rfl⟩

/-- `divWad` returns `x * 10^18 / y` rounded down, if `y` is not 0 and
    `x * 10^18` is a word. Otherwise it reverts with `DivWadFailed()`. -/
theorem divWad_exact (x y : U256) : divWad x y =
    if h : y.val ≠ 0 ∧ x.val * 10^18 < 2^256 then
      pure ⟨x.val * 10^18 / y.val,Nat.lt_of_le_of_lt (Nat.div_le_self ..) h.2⟩
    else throw DivWadFailed := by
  unfold divWad
  by_cases small : y.val ≠ 0 ∧ x.val * 10^18 < 2^256
  · rw [dite_eq_left small]
    refine (ite_eq_right fun h => (wad_test x y).mp h small).trans (same_word ?_)
    show wdiv (wmul x.val (10^18)) y.val = _
    unfold wdiv wmul
    rw [ite_eq_right small.1, Nat.mod_eq_of_lt small.2]
  · rw [dite_eq_right small]
    exact stop ((wad_test x y).mpr small)

/-- `divWadUp` is the same, rounded up. -/
theorem divWadUp_exact (x y : U256) : divWadUp x y =
    if h : y.val ≠ 0 ∧ x.val * 10^18 < 2^256 then
      pure ⟨(x.val * 10^18 + (y.val - 1)) / y.val,up_lt (Nat.pos_of_ne_zero h.1) h.2⟩
    else throw DivWadFailed := by
  unfold divWadUp
  by_cases small : y.val ≠ 0 ∧ x.val * 10^18 < 2^256
  · rw [dite_eq_left small]
    refine (ite_eq_right fun h => (wad_test x y).mp h small).trans (same_word ?_)
    have pos := Nat.pos_of_ne_zero small.1
    show wadd (wiszero (wiszero (wmod (wmul x.val (10^18)) y.val))) (wdiv (wmul x.val (10^18)) y.val) = _
    unfold wmod wdiv wmul
    rw [ite_eq_right small.1, ite_eq_right small.1, Nat.mod_eq_of_lt small.2]
    exact ceil_word pos (up_lt pos small.2)
  · rw [dite_eq_right small]
    exact stop ((wad_test x y).mpr small)

/-- info: 'Solady.fullMulDiv_exact' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms fullMulDiv_exact

/-- info: 'Solady.fullMulDivUp_exact' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms fullMulDivUp_exact

/-- info: 'Solady.mulWad_exact' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms mulWad_exact

/-- info: 'Solady.mulWadUp_exact' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms mulWadUp_exact

/-- info: 'Solady.divWad_exact' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms divWad_exact

/-- info: 'Solady.divWadUp_exact' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms divWadUp_exact

end Solady
