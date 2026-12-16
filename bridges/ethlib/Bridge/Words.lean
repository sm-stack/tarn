import Adder.Evm
import Adder.Plain
import EthLib.Execution.Evm.Call.MessageCall

namespace Osaka
open EthLib.Base EthLib.Execution.Evm Adder

theorem sub_eq (a b : U256) : (sub a b).toNat = (a.toNat + W - b.toNat) % W := by
  rw [sub, BitVec.toNat_sub, W]
  congr 1
  have := b.isLt
  omega

theorem clz_eq (a : U256) : (countLeadingZeros a).toNat = clzW a.toNat := by
  simp only [countLeadingZeros, bitLength, BitVec.toNat_ofNat, clzW, W, Nat.mod_eq_of_lt a.isLt]
  split <;> omega

theorem byte_eq (i a : U256) : (getByte i a).toNat =
    if i.toNat < 32 then a.toNat / 256 ^ (31 - i.toNat) % 256 else 0 := by
  unfold getByte
  split
  · rw [ite_eq_right_iff.mpr (by intro h; omega)]
    rfl
  · rw [ite_eq_left_iff.mpr (by intro h; omega), BitVec.toNat_and, BitVec.toNat_ushiftRight,
      Nat.shiftRight_eq_div_pow, Nat.mul_comm, Nat.pow_mul]
    exact Nat.and_two_pow_sub_one_eq_mod _ 8

theorem slt_eq (a b : U256) : (signedLessThan a b).toNat = sltW a.toNat b.toNat := by
  have := a.isLt
  have := b.isLt
  simp only [signedLessThan, U256.toSigned, sltW, isNeg, decide_eq_true_eq, decide_eq_decide]
  repeat' split
  all_goals first | rfl | omega

theorem sar_eq (s a : U256) : (bitwiseSar s a).toNat = sarW s.toNat a.toNat := by
  have ha := a.isLt
  simp only [bitwiseSar, sarW, U256.toSigned, U256.fromSigned, W]
  by_cases neg : 2 ^ 255 ≤ a.toNat
  · simp only [ite_eq_right (Nat.not_lt.mpr neg), ite_eq_left neg]
    split
    · rw [show (a.toNat : Int) - 2 ^ 256 = Int.negSucc (2 ^ 256 - 1 - a.toNat) by
            rw [Int.negSucc_eq]; omega, Int.negSucc_shiftRight, Int.negSucc_eq,
          Nat.shiftRight_eq_div_pow, BitVec.toNat_ofInt]
      have := Nat.div_le_self (2 ^ 256 - 1 - a.toNat) (2 ^ s.toNat)
      generalize (2 ^ 256 - 1 - a.toNat) / 2 ^ s.toNat = q at *
      rw [← Int.add_emod_right, Int.emod_eq_of_lt (by omega) (by omega)]
      omega
    · rw [ite_eq_right (by omega)]
      rfl
  · simp only [ite_eq_left (Nat.lt_of_not_ge neg), ite_eq_right neg]
    split
    · rw [← Int.natCast_shiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofInt]
      have := Nat.div_le_self a.toNat (2 ^ s.toNat)
      generalize a.toNat / 2 ^ s.toNat = q at *
      rw [Int.emod_eq_of_lt (by omega) (by omega)]
      omega
    · rw [ite_eq_left (by omega)]
      rfl

private theorem parts (a : U256) :
    (U256.toSigned a).natAbs = mag a.toNat ∧
    (U256.toSigned a = 0 ↔ a.toNat = 0) ∧
    (0 < U256.toSigned a ↔ 0 < a.toNat ∧ isNeg a.toNat = false) ∧
    (U256.toSigned a < 0 ↔ isNeg a.toNat = true) := by
  have := a.isLt
  simp only [U256.toSigned, mag, W, isNeg, decide_eq_true_eq, decide_eq_false_iff_not]
  repeat' split
  all_goals first | rfl | omega

private theorem encode (b : Bool) (m : Nat) :
    (U256.fromSigned ((if b then -1 else 1 : Int) * m)).toNat = signed b m := by
  cases b <;> simp [U256.fromSigned, signed, W] <;> omega

private theorem sign (a : U256) (h : a.toNat ≠ 0) :
    (U256.toSigned a).sign = if isNeg a.toNat then -1 else 1 := by
  split
  · exact Int.sign_eq_neg_one_of_neg ((parts a).2.2.2.mpr ‹_›)
  · exact Int.sign_eq_one_of_pos ((parts a).2.2.1.mpr ⟨by omega, by simp_all⟩)

theorem sdiv_eq (a b : U256) : (sdiv a b).toNat = sdivW a.toNat b.toNat := by
  simp only [sdiv, sdivW, (parts b).2.1, (parts a).1, (parts b).1]
  split
  · rfl
  rename_i hb
  split
  · rename_i h
    have ha : a.toNat = 2 ^ 255 := by
      have := h.1
      unfold U256.toSigned at this
      split at this <;> omega
    have hbn : b.toNat = 2 ^ 256 - 1 := by
      have := h.2
      unfold U256.toSigned at this
      split at this <;> omega
    rw [ha, hbn]
    decide
  by_cases ha : a.toNat = 0
  · simp [ha, (parts a).2.1.mpr ha, mag, signed, W, U256.fromSigned, isNeg]
  rw [Int.sign_mul, sign a ha, sign b hb, ← encode]
  cases isNeg a.toNat <;> cases isNeg b.toNat <;> rfl

theorem smod_eq (a b : U256) : (smod a b).toNat = smodW a.toNat b.toNat := by
  simp only [smod, smodW, (parts b).2.1, (parts a).1, (parts b).1]
  split
  · rfl
  by_cases ha : a.toNat = 0
  · simp [ha, (parts a).2.1.mpr ha, mag, signed, W, U256.fromSigned, isNeg]
  rw [sign a ha, encode]

end Osaka
