-- SPDX-License-Identifier: MIT
/- What the functions of Main.lean find: the highest and the lowest bit, how
   many are set, whether it is one alone, and where two words part. Nothing is
   said here of `countZeroBytes`, `reverseBits` and `reverseBytes`, and of the
   prefixes only the one by bits. -/
import Main

namespace Solady
open Tarn hiding dispatch
open Tarn.Tx

/-! ### The highest bit -/

/-- The size of a word that is not 0. -/
private theorem size {x : Nat} (nz : x ≠ 0) (word : x < 2^256) :
    x.log2 < 256 ∧ 2 ^ x.log2 ≤ x ∧ x < 2 ^ (x.log2 + 1) ∧ wclz x = 255 - x.log2 := by
  have n : x.log2 < 256 := (Nat.log2_lt nz).mpr word
  refine ⟨n,Nat.log2_self_le nz,Nat.lt_log2_self,?_⟩
  unfold wclz clzW
  dsimp only
  rw [show x % W = x from Nat.mod_eq_of_lt word, ite_eq_right nz]

private theorem flip : ∀ n, n < 256 → wxor (wxor 255 (255 - n)) (wmul 255 0) = n := by decide +kernel

private theorem highest_eq {x : U256} (nz : x.val ≠ 0) : (highest x).val = x.val.log2 := by
  obtain ⟨n,_,_,zeros⟩ := size nz x.bound
  show wxor (wxor 255 (wclz x.val)) (wmul 255 (wiszero x.val)) = _
  rw [zeros, show wiszero x.val = 0 from ite_eq_right nz, flip _ n]

private theorem highest_zero {x : U256} (z : x.val = 0) : (highest x).val = 256 := by
  show wxor (wxor 255 (wclz x.val)) (wmul 255 (wiszero x.val)) = _
  rw [z]
  rfl

/-- `fls` is the index of the highest bit that is set, and 256 for 0. -/
theorem fls_exact (x : U256) : ∃ r : U256, fls x = pure r ∧
    (x.val = 0 ∧ r.val = 256 ∨ x.val ≠ 0 ∧ 2 ^ r.val ≤ x.val ∧ x.val < 2 ^ (r.val + 1)) := by
  refine ⟨_,rfl,?_⟩
  by_cases z : x.val = 0
  · exact .inl ⟨z,highest_zero z⟩
  · obtain ⟨_,low,high,_⟩ := size z x.bound
    exact .inr ⟨z,by rw [highest_eq z]; exact low,by rw [highest_eq z]; exact high⟩

/-- `clz` is how many bits are 0 above it, 256 for 0. -/
theorem clz_exact (x : U256) : ∃ r : U256, zeros x = pure r ∧
    (x.val = 0 ∧ r.val = 256 ∨ x.val ≠ 0 ∧ r.val < 256 ∧ 2 ^ (255 - r.val) ≤ x.val ∧ x.val < 2 ^ (256 - r.val)) := by
  refine ⟨_,rfl,?_⟩
  show x.val = 0 ∧ wclz x.val = 256 ∨ _ ∧ wclz x.val < 256 ∧ 2 ^ (255 - wclz x.val) ≤ _ ∧ _ < 2 ^ (256 - wclz x.val)
  by_cases z : x.val = 0
  · exact .inl ⟨z,by rw [z]; rfl⟩
  · obtain ⟨n,low,high,zeros⟩ := size z x.bound
    rw [zeros, show 255 - (255 - x.val.log2) = x.val.log2 by omega,
      show 256 - (255 - x.val.log2) = x.val.log2 + 1 by omega]
    exact .inr ⟨z,by omega,low,high⟩

/-! ### The lowest bit -/

private theorem disjoint : ∀ (n e : Nat), e < 2^n → e &&& (2^n - 1 - e) = 0
  | 0, e, h => by simp only [show e = 0 by omega, Nat.zero_and]
  | n+1, e, h => by
    have ih := disjoint n (e/2) (by omega)
    have half : (e &&& (2^(n+1) - 1 - e)) / 2 = 0 := by
      rw [Nat.and_div_two, show (2^(n+1) - 1 - e) / 2 = 2^n - 1 - e/2 by omega, ih]
    have last : (e &&& (2^(n+1) - 1 - e)) % 2 = 0 := by
      have := Nat.and_mod_two_pow (a := e) (b := 2^(n+1) - 1 - e) (n := 1)
      rw [Nat.pow_one] at this
      rw [this]
      rcases Nat.mod_two_eq_zero_or_one e with z | o
      · rw [z, Nat.zero_and]
      · rw [show (2^(n+1) - 1 - e) % 2 = 0 by omega, Nat.and_zero]
    omega

private theorem parity (a b : Nat) : (a &&& b) % 2 = (a % 2 &&& b % 2) := by
  have := Nat.and_mod_two_pow (a := a) (b := b) (n := 1)
  rwa [Nat.pow_one] at this

/-- A number and its negative share the lowest bit alone. -/
private theorem lowest : ∀ (n d : Nat), 0 < d → d < 2^n →
    ∃ k o, k < n ∧ o % 2 = 1 ∧ d = 2^k * o ∧ d &&& (2^n - d) = 2^k
  | 0, d, pos, lt => absurd lt (by omega)
  | n+1, d, pos, lt => by
    rcases Nat.mod_two_eq_zero_or_one d with z | o
    · obtain ⟨k,o,hk,odd,eq,low⟩ := lowest n (d/2) (by omega) (by omega)
      refine ⟨k+1,o,by omega,odd,?_,?_⟩
      · rw [Nat.pow_succ, Nat.mul_right_comm, ← eq]; omega
      · have half : (d &&& (2^(n+1) - d)) / 2 = 2^k := by
          rw [Nat.and_div_two, show (2^(n+1) - d) / 2 = 2^n - d/2 by omega, low]
        have last := parity d (2^(n+1) - d)
        rw [z, Nat.zero_and] at last
        rw [show 2^(k+1) = 2 * 2^k by rw [Nat.pow_succ, Nat.mul_comm]]
        omega
    · refine ⟨0,d,by omega,o,by omega,?_⟩
      have half : (d &&& (2^(n+1) - d)) / 2 = 0 := by
        rw [Nat.and_div_two, show (2^(n+1) - d) / 2 = 2^n - 1 - d/2 by omega, disjoint n (d/2) (by omega)]
      have last := parity d (2^(n+1) - d)
      rw [o, show (2^(n+1) - d) % 2 = 1 by omega] at last
      have : (1 &&& 1 : Nat) = 1 := rfl
      omega

private theorem log2_pow (k : Nat) : (2^k).log2 = k :=
  (Nat.log2_eq_iff (Nat.ne_of_gt (Nat.two_pow_pos k))).mpr ⟨Nat.le_refl _,by
    have := Nat.two_pow_pos k
    rw [Nat.pow_succ]
    omega⟩

/-- `ffs` is the index of the lowest bit that is set, and 256 for 0: the word
    is that power of 2 times an odd number. -/
theorem ffs_exact (x : U256) : ∃ r : U256, ffs x = pure r ∧
    (x.val = 0 ∧ r.val = 256 ∨ ∃ o, o % 2 = 1 ∧ x.val = 2 ^ r.val * o) := by
  refine ⟨highest (and x (add (not x) 1)),rfl,?_⟩
  have value : (and x (add (not x) 1)).val = x.val &&& ((2^256 - x.val) % 2^256) := by
    show x.val &&& (wnot x.val + 1) % 2^256 = _
    have := x.bound
    rw [show wnot x.val + 1 = 2^256 - x.val by unfold wnot; omega]
  by_cases z : x.val = 0
  · exact .inl ⟨z,highest_zero (by rw [value, z]; rfl)⟩
  · obtain ⟨k,o,_,odd,eq,low⟩ := lowest 256 x.val (Nat.pos_of_ne_zero z) x.bound
    rw [Nat.mod_eq_of_lt (show 2^256 - x.val < 2^256 by omega), low] at value
    refine .inr ⟨o,odd,?_⟩
    rw [highest_eq (by rw [value]; exact Nat.ne_of_gt (Nat.two_pow_pos k)), value, log2_pow]
    exact eq

/-! ### One bit alone -/

private theorem less {x : Nat} (nz : x ≠ 0) (word : x < 2^256) : wsub x 1 = x - 1 := by unfold wsub; omega

private theorem alone : ∀ (n x : Nat), 0 < x → x < 2^n → (x &&& (x - 1) = 0 ↔ ∃ k, x = 2^k)
  | 0, x, pos, lt => absurd lt (by omega)
  | n+1, x, pos, lt => by
    have half : (x &&& (x - 1)) / 2 = x / 2 &&& (x - 1) / 2 := Nat.and_div_two
    have last := parity x (x - 1)
    rcases Nat.mod_two_eq_zero_or_one x with z | o
    · rw [z, Nat.zero_and] at last
      rw [show (x - 1) / 2 = x / 2 - 1 by omega] at half
      refine Iff.trans ⟨fun h => ?_,fun h => ?_⟩ ((alone n (x/2) (by omega) (by omega)).trans ⟨fun e => ?_,fun e => ?_⟩)
      · rw [← half, h]
      · rw [h] at half
        omega
      · obtain ⟨k,h⟩ := e
        refine ⟨k+1,?_⟩
        rw [Nat.pow_succ, ← h]
        omega
      · obtain ⟨k,h⟩ := e
        cases k with
        | zero =>
          rw [Nat.pow_zero] at h
          exact absurd h (by omega)
        | succ k => exact ⟨k,by rw [h, Nat.pow_succ, Nat.mul_div_cancel _ (by decide)]⟩
    · rw [show (x - 1) % 2 = 0 by omega, Nat.and_zero] at last
      rw [show (x - 1) / 2 = x / 2 by omega, Nat.and_self] at half
      constructor
      · exact fun h => ⟨0,by rw [h] at half; omega⟩
      · rintro ⟨k,h⟩
        cases k with
        | zero => rw [h]; rfl
        | succ k => rw [Nat.pow_succ] at h; omega

/-- `isPo2` says whether the word is a power of 2. -/
theorem isPo2_exact (x : U256) : ∃ r, isPo2 x = pure [r] ∧
    (r = 1 ∧ (∃ k, x.val = 2^k) ∨ r = 0 ∧ ¬ ∃ k, x.val = 2^k) := by
  refine ⟨_,rfl,?_⟩
  show wiszero (wadd (wand x.val (wsub x.val 1)) (wiszero x.val)) = 1 ∧ _ ∨
    wiszero (wadd (wand x.val (wsub x.val 1)) (wiszero x.val)) = 0 ∧ _
  by_cases z : x.val = 0
  · refine .inr ⟨by rw [z]; rfl,fun ⟨k,h⟩ => ?_⟩
    exact absurd (h.symm.trans z) (Nat.ne_of_gt (Nat.two_pow_pos k))
  · have hx := x.bound
    have value : wadd (wand x.val (wsub x.val 1)) (wiszero x.val) = x.val &&& (x.val - 1) := by
      rw [show wiszero x.val = 0 from ite_eq_right z, less z hx]
      exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt Nat.and_le_left hx)
    have pow := alone 256 x.val (Nat.pos_of_ne_zero z) hx
    rw [value]
    by_cases h : x.val &&& (x.val - 1) = 0
    · exact .inl ⟨ite_eq_left h,pow.mp h⟩
    · exact .inr ⟨ite_eq_right h,fun e => h (pow.mpr e)⟩

/-! ### How many are set -/

/-- How many of the low `n` bits are set. -/
def ones : Nat → Nat → Nat
  | 0, _ => 0
  | n+1, x => x % 2 + ones n (x / 2)

private theorem ones_le : ∀ n x, ones n x ≤ n
  | 0, _ => Nat.le_refl 0
  | n+1, x => by
    have := ones_le n (x / 2)
    unfold ones
    omega

private theorem ones_all : ∀ n x, x < 2^n → ones n x = n → x = 2^n - 1
  | 0, x, lt, _ => by omega
  | n+1, x, lt, h => by
    have := ones_le n (x / 2)
    unfold ones at h
    have := ones_all n (x / 2) (by omega) (by omega)
    have := Nat.two_pow_pos n
    omega

/-- A 1 in each of `n` bytes. -/
private def each : Nat → Nat
  | 0 => 0
  | n+1 => 256 * each n + 1

private theorem each_next (n : Nat) : each (n+1) = 256 * each n + 1 := rfl

/-- The steps of the source on `n` bytes. -/
private def pairs (n x : Nat) : Nat := x - (x / 2 &&& 85 * each n)
private def fours (n x : Nat) : Nat := (x &&& 51 * each n) + (x / 4 &&& 51 * each n)
private def eights (n x : Nat) : Nat := (x + x / 16) &&& 15 * each n

private theorem and_bytes {a b c d : Nat} (hc : c < 256) (hd : d < 256) :
    (256 * a + c) &&& (256 * b + d) = 256 * (a &&& b) + (c &&& d) := by
  have high := Nat.and_div_two_pow (a := 256 * a + c) (b := 256 * b + d) (n := 8)
  have low := Nat.and_mod_two_pow (a := 256 * a + c) (b := 256 * b + d) (n := 8)
  rw [show (256 * a + c) / 2^8 = a by omega, show (256 * b + d) / 2^8 = b by omega] at high
  rw [show (256 * a + c) % 2^8 = c by omega, show (256 * b + d) % 2^8 = d by omega] at low
  omega

private def pair1 (c : Nat) : Nat := c - (c / 2 &&& 85)
private def four1 (c : Nat) : Nat := (c &&& 51) + (c / 4 &&& 51)

private theorem table1 : ∀ c, c < 256 → ∀ b, b < 2 → (b * 128 + c / 2) &&& 85 = c / 2 &&& 85 := by decide +kernel
private theorem table2 : ∀ c, c < 256 → ∀ b, b < 4 → (b * 64 + c / 4) &&& 51 = c / 4 &&& 51 := by decide +kernel
private theorem table3 : ∀ c, c < 256 → pair1 c < 256 ∧ four1 (pair1 c) < 256 ∧ four1 (pair1 c) % 16 ≤ 4 := by decide +kernel
private theorem table4 : ∀ c, c < 256 → ∀ b, b < 5 →
    four1 (pair1 c) + (b * 16 + four1 (pair1 c) / 16) < 256 ∧
      (four1 (pair1 c) + (b * 16 + four1 (pair1 c) / 16)) &&& 15 = ones 8 c := by decide +kernel

private theorem pairs_step (n h c : Nat) (hc : c < 256) :
    pairs (n+1) (256 * h + c) = 256 * pairs n h + pair1 c := by
  unfold pairs pair1
  rw [each_next]
  have t := table1 c hc (h % 2) (Nat.mod_lt _ (by decide))
  rw [show (256 * h + c) / 2 = 256 * (h / 2) + (h % 2 * 128 + c / 2) by omega,
    show 85 * (256 * each n + 1) = 256 * (85 * each n) + 85 by omega, and_bytes (by omega) (by decide), t]
  have a : h / 2 &&& 85 * each n ≤ h / 2 := Nat.and_le_left
  have b : c / 2 &&& 85 ≤ c / 2 := Nat.and_le_left
  omega

private theorem fours_step (n h c : Nat) (hc : c < 256) :
    fours (n+1) (256 * h + c) = 256 * fours n h + four1 c := by
  unfold fours four1
  rw [each_next]
  have t := table2 c hc (h % 4) (Nat.mod_lt _ (by decide))
  rw [show (256 * h + c) / 4 = 256 * (h / 4) + (h % 4 * 64 + c / 4) by omega,
    show 51 * (256 * each n + 1) = 256 * (51 * each n) + 51 by omega, and_bytes hc (by decide),
    and_bytes (by omega) (by decide), t]
  omega

/-- What each byte holds after the steps. -/
private def counts (n x : Nat) : Nat := eights n (fours n (pairs n x))

private theorem nibble : ∀ n x, fours n (pairs n x) % 16 ≤ 4
  | 0, x => by unfold fours each; rw [Nat.mul_zero, Nat.and_zero, Nat.and_zero]; decide
  | n+1, x => by
    have c := Nat.mod_lt x (show 0 < 256 by decide)
    obtain ⟨a,b,t⟩ := table3 _ c
    conv => lhs; rw [← Nat.div_add_mod x 256]
    rw [pairs_step _ _ _ c, fours_step _ _ _ a]
    omega

private theorem counts_step (n x : Nat) :
    counts (n+1) x = 256 * counts n (x / 256) + ones 8 (x % 256) := by
  have c := Nat.mod_lt x (show 0 < 256 by decide)
  obtain ⟨a,b,_⟩ := table3 _ c
  have low := nibble n (x / 256)
  unfold counts
  conv => lhs; rw [← Nat.div_add_mod x 256]
  rw [pairs_step _ _ _ c, fours_step _ _ _ a]
  generalize fours n (pairs n (x / 256)) = h at low ⊢
  obtain ⟨small,t⟩ := table4 _ c (h % 16) (by omega)
  unfold eights
  rw [each, show ∀ u, 256 * h + u + (256 * h + u) / 16 = 256 * (h + h / 16) + (u + (h % 16 * 16 + u / 16)) from
      fun u => by omega, show 15 * (256 * each n + 1) = 256 * (15 * each n) + 15 by omega,
    and_bytes small (by decide), t]

private theorem ones_byte (n x : Nat) : ones (8 * (n+1)) x = ones 8 (x % 256) + ones (8 * n) (x / 256) := by
  rw [show 8 * (n+1) = 8 * n + 8 by omega]
  have d : x / 2 / 2 / 2 / 2 / 2 / 2 / 2 / 2 = x / 256 := by omega
  simp only [ones, d]
  omega

/-- The product adds the bytes up in the highest one. `a` is what lower bytes
    have brought there. -/
private theorem adds : ∀ n x a, n < 32 → a ≤ 8 * (31 - n) →
    (a * each (n+1) + counts (n+1) x * each (n+1)) % 256^(n+1) / 256^n = (a + ones (8 * (n+1)) x) % 256
  | 0, x, a, _, _ => by
    rw [counts_step, ones_byte]
    show (a * 1 + (256 * counts 0 (x / 256) + ones 8 (x % 256)) * 1) % 256^1 / 256^0 = _
    have : ones (8 * 0) (x / 256) = 0 := rfl
    have : counts 0 (x / 256) = 0 := Nat.and_zero _
    omega
  | n+1, x, a, hn, ha => by
    have ih := adds n (x / 256) (a + ones 8 (x % 256)) (by omega) (by have := ones_le 8 (x % 256); omega)
    have few := ones_le 8 (x % 256)
    rw [ones_byte (n+1), ← Nat.add_assoc, ← ih, counts_step (n+1)]
    generalize ones 8 (x % 256) = c at few ⊢
    generalize counts (n+1) (x / 256) = h
    have split : a * each (n+1+1) + (256 * h + c) * each (n+1+1) =
        (a + c) + 256 * ((a + c) * each (n+1) + h * each (n+1)) + 256^(n+1+1) * h := by
      have top : ∀ m, each (m+1) = each m + 256^m := by
        intro m
        induction m with
        | zero => rfl
        | succ m ih =>
          have next := each_next m
          rw [each_next (m+1), ih, Nat.pow_succ]
          omega
      have two : h * each (n+1+1) = h * each (n+1) + 256^(n+1) * h := by rw [top (n+1), Nat.mul_add, Nat.mul_comm h (256^(n+1))]
      have one : ∀ u, u * each (n+1+1) = 256 * (u * each (n+1)) + u := by
        intro u
        rw [each, Nat.mul_add, Nat.mul_one, Nat.mul_left_comm]
      rw [Nat.add_mul, Nat.mul_assoc, two, one a, one c, Nat.pow_succ 256 (n+1), Nat.add_mul, Nat.mul_right_comm]
      omega
    rw [split, Nat.add_mul_mod_self_left]
    generalize (a + c) * each (n+1) + h * each (n+1) = y
    rw [show 256^(n+1+1) = 256 * 256^(n+1) by rw [Nat.pow_succ, Nat.mul_comm], show 256^(n+1) = 256 * 256^n by rw [Nat.pow_succ, Nat.mul_comm]]
    have pos : 0 < 256^n := Nat.pow_pos (by decide)
    have low : (a + c + 256 * y) % (256 * (256 * 256^n)) = a + c + 256 * (y % (256 * 256^n)) := by
      have whole := Nat.div_add_mod y (256 * 256^n)
      have less := Nat.mod_lt y (show 0 < 256 * 256^n by omega)
      rw [show a + c + 256 * y = (a + c + 256 * (y % (256 * 256^n))) + 256 * (256 * 256^n) * (y / (256 * 256^n)) by
        rw [Nat.mul_assoc 256 (256 * 256^n)]; omega, Nat.add_mul_mod_self_left]
      exact Nat.mod_eq_of_lt (by omega)
    rw [low, ← Nat.div_div_eq_div_mul, show (a + c + 256 * (y % (256 * 256^n))) / 256 = y % (256 * 256^n) by omega]

private theorem mask3 : (div MAX 3).val = 85 * each 32 := by decide +kernel
private theorem mask5 : (div MAX 5).val = 51 * each 32 := by decide +kernel
private theorem mask17 : (div MAX 17).val = 15 * each 32 := by decide +kernel
private theorem mask255 : (div MAX 255).val = each 32 := by decide +kernel

private theorem fours_lt : ∀ n x, fours n (pairs n x) + fours n (pairs n x) / 16 < 256^n
  | 0, x => by unfold fours each; rw [Nat.mul_zero, Nat.and_zero, Nat.and_zero]; decide
  | n+1, x => by
    have ih := fours_lt n (x / 256)
    have c := Nat.mod_lt x (show 0 < 256 by decide)
    obtain ⟨a,b,_⟩ := table3 _ c
    have low := nibble n (x / 256)
    conv => lhs; rw [← Nat.div_add_mod x 256]
    rw [pairs_step _ _ _ c, fours_step _ _ _ a, Nat.pow_succ]
    generalize fours n (pairs n (x / 256)) = h at ih low ⊢
    have := (table4 _ c (h % 16) (by omega)).1
    omega

private theorem pow32 : (256 : Nat)^32 = 2^256 := by decide

private theorem pairs_word (x : U256) : (sub x (and (shr 1 x) (div MAX 3))).val = pairs 32 x.val := by
  show wsub x.val (wand (wshr 1 x.val) (div MAX 3).val) = _
  rw [mask3]
  have hx := x.bound
  have le : wand (wshr 1 x.val) (85 * each 32) ≤ x.val := Nat.le_trans Nat.and_le_left (Nat.div_le_self ..)
  show wsub x.val (wand (wshr 1 x.val) (85 * each 32)) = x.val - wand (wshr 1 x.val) (85 * each 32)
  unfold wsub
  omega

private theorem fours_word (x p : U256) (h : p.val = pairs 32 x.val) :
    (add (and p (div MAX 5)) (and (shr 2 p) (div MAX 5))).val = fours 32 (pairs 32 x.val) := by
  have bound := fours_lt 32 x.val
  rw [pow32] at bound
  show wadd (wand p.val (div MAX 5).val) (wand (wshr 2 p.val) (div MAX 5).val) = _
  rw [mask5, h]
  exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_right ..) bound)

private theorem eights_word (x p : U256) (h : p.val = fours 32 (pairs 32 x.val)) :
    (and (add p (shr 4 p)) (div MAX 17)).val = counts 32 x.val := by
  have bound := fours_lt 32 x.val
  rw [pow32] at bound
  show wand (wadd p.val (wshr 4 p.val)) (div MAX 17).val = _
  rw [mask17, h, show wadd (fours 32 (pairs 32 x.val)) (wshr 4 (fours 32 (pairs 32 x.val))) =
    fours 32 (pairs 32 x.val) + fours 32 (pairs 32 x.val) / 16 from Nat.mod_eq_of_lt bound]
  rfl

/-! What follows names each value before the kernel compares two of them, since
    it would take `counts 32` and `ones 256` apart. -/

private theorem high_byte (a b : Nat) : wshr 248 (wmul a b) = a * b % 2^256 / 2^248 := rfl

private theorem sum_word (x p : U256) (h : p.val = counts 32 x.val) :
    (shr 248 (mul p (div MAX 255))).val = ones 256 x.val % 256 := by
  have sum := adds 31 x.val 0 (by decide) (by decide)
  simp only [Nat.zero_mul, Nat.zero_add, Nat.reduceAdd, Nat.reduceMul] at sum
  rw [pow32, show (256 : Nat)^31 = 2^248 by decide] at sum
  exact (high_byte p.val (div MAX 255).val).trans (by rw [mask255, h]; exact sum)

private theorem last_word (x p : U256) (m : Nat) (h : p.val = m % 256) (most : m ≤ 256)
    (all : m = 256 ↔ x.val = MAX.val) : (or (shl 8 (eq x MAX)) p).val = m := by
  show wor (wshl 8 (weq x.val MAX.val)) p.val = _
  rw [h]
  by_cases c : x.val = MAX.val
  · rw [all.mpr c, show weq x.val MAX.val = 1 from ite_eq_left c]
    decide
  · have : m ≠ 256 := fun h => c (all.mp h)
    rw [show weq x.val MAX.val = 0 from ite_eq_right c, show ∀ y, wor (wshl 8 0) y = y from Nat.zero_or]
    omega

private theorem ones_max : ones 256 MAX.val = 256 := by decide +kernel

private theorem full (x : U256) : ones 256 x.val = 256 ↔ x.val = MAX.val :=
  ⟨fun h => (ones_all 256 x.val x.bound h).trans (by decide),fun h => (congrArg (ones 256) h).trans ones_max⟩

/-- `popCount` is how many of the 256 bits are set. -/
theorem popCount_exact (x : U256) : ∃ r : U256, popCount x = pure r ∧ r.val = ones 256 x.val :=
  ⟨_,rfl,last_word x _ _ (sum_word x _ (eights_word x _ (fours_word x _ (pairs_word x)))) (ones_le ..) (full x)⟩

/-! ### Where two words part -/

private theorem apart {a b : Nat} (h : a ^^^ b = 0) : a = b := by
  have := congrArg (· ^^^ b) h
  rwa [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero, Nat.zero_xor] at this

private theorem prefix_val (x y : U256) : (cleared x (sub 256 (clz (xor x y)))).val =
    wshl (wsub 256 (wclz (wxor x.val y.val))) (wshr (wsub 256 (wclz (wxor x.val y.val))) x.val) := rfl

/-- `commonBitPrefix` keeps the bits above `s` and clears the others: there the
    words are the same, and `s` is the least number for which they are. -/
theorem commonBitPrefix_exact (x y : U256) : ∃ (r : U256) (s : Nat), commonBitPrefix x y = pure r ∧
    r.val = x.val / 2^s * 2^s ∧ x.val / 2^s = y.val / 2^s ∧ ∀ t, x.val / 2^t = y.val / 2^t → s ≤ t := by
  have hx := x.bound
  have same (t : Nat) : x.val / 2^t = y.val / 2^t ↔ (x.val ^^^ y.val) / 2^t = 0 := by
    rw [Nat.xor_div_two_pow]
    exact ⟨fun h => by rw [h]; exact Nat.xor_self _,fun h => apart h⟩
  by_cases z : x.val ^^^ y.val = 0
  · refine ⟨_,0,rfl,?_,(same 0).mpr (by rw [z]),fun _ _ => Nat.zero_le _⟩
    rw [prefix_val, show wxor x.val y.val = 0 from z]
    show x.val / 2^0 * 2^0 % 2^256 = _
    omega
  · obtain ⟨n,low,high,zeros⟩ := size z (Nat.xor_lt_two_pow hx y.bound)
    refine ⟨_,(x.val ^^^ y.val).log2 + 1,rfl,?_,(same _).mpr (Nat.div_eq_of_lt high),fun t h => ?_⟩
    · rw [prefix_val, show wclz (wxor x.val y.val) = 255 - (x.val ^^^ y.val).log2 from zeros]
      generalize (x.val ^^^ y.val).log2 = k at n
      rw [show wsub 256 (255 - k) = k + 1 by unfold wsub; omega]
      by_cases top : k + 1 < 256
      · rw [show wshr (k + 1) x.val = x.val / 2^(k+1) from ite_eq_left top, show ∀ a, wshl (k + 1) a = a * 2^(k+1) % 2^256 from
          fun a => ite_eq_left top]
        exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_mul_le_self ..) hx)
      · rw [show k + 1 = 256 by omega, Nat.div_eq_of_lt hx, Nat.zero_mul]
        exact ite_eq_right (by decide)
    · refine Nat.lt_of_not_le fun le => ?_
      have : 2^t ≤ x.val ^^^ y.val := Nat.le_trans (Nat.pow_le_pow_right (by decide) le) low
      have := Nat.div_pos this (Nat.two_pow_pos t)
      rw [(same t).mp h] at this
      exact absurd this (by decide)

/-- info: 'Solady.fls_exact' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms fls_exact

/-- info: 'Solady.clz_exact' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms clz_exact

/-- info: 'Solady.ffs_exact' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ffs_exact

/-- info: 'Solady.isPo2_exact' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms isPo2_exact

/-- info: 'Solady.popCount_exact' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms popCount_exact

/-- info: 'Solady.commonBitPrefix_exact' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms commonBitPrefix_exact

end Solady
