-- SPDX-License-Identifier: MIT
/- The two alphabets, the split into six-bit digits and the inverse
   operation on a quartet. Invalid characters have no RFC meaning. -/
import Packing

namespace Base64
open Tarn hiding dispatch
open Tarn.Tx

def ascii (safe : Bool) (i : Nat) : Nat :=
  if i < 26 then 65 + i
  else if i < 52 then 97 + (i-26)
  else if i < 62 then 48 + (i-52)
  else if i = 62 then if safe then 45 else 43
  else if safe then 95 else 47

def digit (c : Nat) : Nat :=
  if 65 ≤ c ∧ c ≤ 90 then c - 65
  else if 97 ≤ c ∧ c ≤ 122 then c - 97 + 26
  else if 48 ≤ c ∧ c ≤ 57 then c - 48 + 52
  else if c = 43 ∨ c = 45 then 62
  else if c = 47 ∨ c = 95 ∨ c = 44 then 63
  else 0

set_option maxRecDepth 4096 in
theorem alphabet : ∀ safe : Bool, ∀ i, i < 64 → letter safe i = ascii safe i ∧ ascii safe i < 128 ∧
    digit (ascii safe i) = i := by decide +kernel

set_option maxRecDepth 4096 in
theorem inverse : ∀ c, c < 256 → value c = digit c ∧ digit c < 64 := by decide +kernel

/-- The unused positions of a short group are equals signs, or the zero
    bytes of ABI padding when the requested string ends before them. -/
def four (safe bare : Bool) (left a b c : Nat) : List Nat :=
  let pad := if bare then 0 else 61
  [ascii safe (a / 4),
   ascii safe (a % 4 * 16 + (if left = 1 then 0 else b / 16)),
   if left < 2 then pad else ascii safe (b % 16 * 4 + (if left = 2 then 0 else c / 64)),
   if left < 3 then pad else ascii safe (c % 64)]

theorem byte_lt (i x : Nat) : wbyte i x < 256 := by
  unfold wbyte
  split
  · exact Nat.mod_lt _ (by decide)
  · decide

private theorem join_four {a b c d : Nat} (ha : a < 256) (hb : b < 256) (hc : c < 256) (hd : d < 256) :
    let q := wadd (wadd (wshl 24 a) (wshl 16 b)) (wadd (wshl 8 c) d)
    q < 256^4 ∧ bytesOf 4 q = [a,b,c,d] := by
  have eq : wadd (wadd (wshl 24 a) (wshl 16 b)) (wadd (wshl 8 c) d) = beNat [a,b,c,d] 0 := by
    simp only [wadd, wshl, beNat, ite_eq_left (by decide : 24 < 256), ite_eq_left (by decide : 16 < 256),
      ite_eq_left (by decide : 8 < 256)]
    omega
  dsimp only
  rw [eq]
  refine ⟨by simp only [beNat]; omega, Kernel.bytesOf_beNat [a,b,c,d] ?_⟩
  simp [ha,hb,hc,hd]

private theorem second (x : Nat) : x / 16 % 64 = (x / 256 % 256) % 4 * 16 + (x % 256) / 16 := by
  omega

private theorem third (x : Nat) : x / 64 % 64 = (x / 256 % 256) % 16 * 4 + (x % 256) / 64 := by
  omega

private theorem mask (x k : Nat) (h : k = 48 ∨ k = 60) :
    wand x k = x % 64 / (64-k) * (64-k) := by
  have cut : x &&& 63 = x % 64 := and_low 6 x
  have low : 63 &&& k = k := by rcases h with rfl | rfl <;> decide
  have table : ∀ i, i < 64 → ∀ m, m = 48 ∨ m = 60 → i &&& m = i / (64-m) * (64-m) := by
    intro i lt m hm
    rcases hm with rfl | rfl
    · exact (by decide +kernel : ∀ i, i < 64 → i &&& 48 = i / 16 * 16) i lt
    · exact (by decide +kernel : ∀ i, i < 64 → i &&& 60 = i / 4 * 4) i lt
  rw [← table _ (by omega) k h, ← cut, Nat.and_assoc, low]
  rfl

private theorem pad_or {x p : Nat} (hx : x < 128) (hp : p < 128) (i n : Nat) :
    wadd (wmul (wlt i n) x) (wmul (wlt n (i+1)) p) = if n < i+1 then p else x := by
  unfold wadd wmul wlt
  by_cases h : n < i+1
  · rw [ite_eq_left h, ite_eq_right (by omega)]
    simp only [Nat.zero_mul, Nat.zero_mod, Nat.one_mul, Nat.zero_add, ite_eq_left h, Nat.mod_eq_of_lt (show p < 2^256 by omega)]
  · rw [ite_eq_right h, ite_eq_left (by omega)]
    simp only [Nat.zero_mul, Nat.zero_mod, Nat.one_mul, Nat.add_zero, ite_eq_right h, Nat.mod_eq_of_lt (show x < 2^256 by omega)]

theorem quartet_exact (safe bare : Bool) (left x : Nat) (lt : x < 2^256) :
    quartet safe bare left x < 256^4 ∧ bytesOf 4 (quartet safe bare left x) =
      four safe bare left (wbyte 0 x) (wbyte 1 x) (wbyte 2 x) := by
  let a := wbyte 0 x
  let b := wbyte 1 x
  let c := wbyte 2 x
  have ha : a < 256 := byte_lt ..
  have hb : b < 256 := byte_lt ..
  have hc : c < 256 := byte_lt ..
  have ea : wshr 250 x = a / 4 := by
    change x / (2^248 * 4) = (x / 2^248 % 256) / 4
    rw [← Nat.div_div_eq_div_mul, Nat.mod_eq_of_lt (show x / 2^248 < 256 by omega)]
  have eb : wand (wshr 244 x) (if left = 1 then 48 else 63) =
      a % 4 * 16 + (if left = 1 then 0 else b / 16) := by
    have e : wshr 244 x % 64 = a % 4 * 16 + b / 16 := by
      change (x / (2^240 * 16)) % 64 = (x / (2^240 * 256) % 256) % 4 * 16 + (x / 2^240 % 256) / 16
      rw [← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
      exact second _
    split
    · rw [mask _ _ (.inl rfl), e]; omega
    · exact (and_low 6 _).trans e
  have ec : wand (wshr 238 x) (if left = 2 then 60 else 63) =
      b % 16 * 4 + (if left = 2 then 0 else c / 64) := by
    have e : wshr 238 x % 64 = b % 16 * 4 + c / 64 := by
      change (x / (2^232 * 64)) % 64 = (x / (2^232 * 256) % 256) % 16 * 4 + (x / 2^232 % 256) / 64
      rw [← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
      exact third _
    split
    · rw [mask _ _ (.inr rfl), e]; omega
    · exact (and_low 6 _).trans e
  have ed : wmod (wshr 232 x) 64 = c % 64 :=
    (Nat.mod_mod_of_dvd (x / 2^232) (by decide : 64 ∣ 256)).symm
  have la := alphabet safe (a / 4) (by omega)
  have lb := alphabet safe (a % 4 * 16 + (if left = 1 then 0 else b / 16)) (by split <;> omega)
  have lc := alphabet safe (b % 16 * 4 + (if left = 2 then 0 else c / 64)) (by split <;> omega)
  have ld := alphabet safe (c % 64) (by omega)
  have hp : (if bare then 0 else 61) < 128 := by split <;> decide
  unfold quartet four
  rw [ea, eb, ec, ed, la.1, lb.1, lc.1, ld.1]
  dsimp only
  rw [pad_or lc.2.1 hp 1 left, pad_or ld.2.1 hp 2 left]
  apply join_four
  · exact Nat.lt_trans la.2.1 (by decide)
  · exact Nat.lt_trans lb.2.1 (by decide)
  · split
    · split <;> decide
    · exact Nat.lt_trans lc.2.1 (by decide)
  · split
    · split <;> decide
    · exact Nat.lt_trans ld.2.1 (by decide)

/-- Bytes of a decoded quartet, from most to least significant. -/
def three (a b c d : Nat) : List Nat :=
  [digit a * 4 + digit b / 16,
   digit b % 16 * 16 + digit c / 4,
   digit c % 4 * 64 + digit d]

private theorem join_three {a b c d : Nat} (ha : a < 64) (hb : b < 64) (hc : c < 64) (hd : d < 64) :
    let q := wadd (wadd (wshl 18 a) (wshl 12 b)) (wadd (wshl 6 c) d)
    q < 256^3 ∧ bytesOf 3 q = [a*4 + b/16, b%16*16 + c/4, c%4*64 + d] := by
  have eq : wadd (wadd (wshl 18 a) (wshl 12 b)) (wadd (wshl 6 c) d) =
      beNat [a*4 + b/16, b%16*16 + c/4, c%4*64 + d] 0 := by
    simp only [wadd, wshl, beNat, ite_eq_left (by decide : 18 < 256), ite_eq_left (by decide : 12 < 256),
      ite_eq_left (by decide : 6 < 256)]
    omega
  dsimp only
  rw [eq]
  refine ⟨by simp only [beNat]; omega, Kernel.bytesOf_beNat [_,_,_] ?_⟩
  simp only [List.mem_cons, List.not_mem_nil]
  intro v h
  rcases h with rfl | rfl | rfl | h <;> first | contradiction | omega

theorem triple_exact (x : Nat) : triple x < 256^3 ∧ bytesOf 3 (triple x) =
    three (wbyte 0 x) (wbyte 1 x) (wbyte 2 x) (wbyte 3 x) := by
  have h (i : Nat) := inverse _ (byte_lt i x)
  unfold triple three
  rw [(h 0).1, (h 1).1, (h 2).1, (h 3).1]
  exact join_three (h 0).2 (h 1).2 (h 2).2 (h 3).2

theorem at_byte (cd : TxCall) (off i : Nat) (lt : i < 32) :
    wbyte i (cd.toCall.word off) = cd.data (off+i) % 256 := by
  have h := Kernel.bytesAt_getD cd.data 32 off i lt
  rw [Kernel.bytesAt_word, ← Kernel.wordBytes_eq, Kernel.getD_of_lt _ (by simpa [wordBytes] using lt)] at h
  simp only [wordBytes, List.getElem_map, List.getElem_range] at h
  rw [wbyte, ite_eq_left lt]
  exact h

end Base64
