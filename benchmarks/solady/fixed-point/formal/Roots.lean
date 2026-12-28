-- SPDX-License-Identifier: MIT
/- That six steps of Newton's method from the first guess of `sqrt` end
   at the root rounded down or one above it, for every word. On natural
   numbers: RootsProof.lean says that no step wraps.

   A step never ends below the root. How far above it ends is the square of
   how far it began, over twice the root, plus 1. So a word is as good as
   any other of its size in bits, and the kernel runs the bounds of each size. -/

namespace Roots

/-- A step for the square root of `x`. -/
def step2 (x z : Nat) : Nat := (z + x / z) / 2

private theorem amgm {s z : Nat} (h : z ≤ 2 * s) : (2 * s - z) * z ≤ s * s := by
  rcases Nat.le_total z s with le | le
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le le
    rw [show 2 * (z + k) - z = z + 2 * k by omega]
    simp only [Nat.add_mul, Nat.mul_add, Nat.mul_assoc, Nat.mul_comm k z]
    omega
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le le
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show k ≤ s by omega)
    rw [show 2 * (k + j) - (k + j + k) = j by omega]
    simp only [Nat.add_mul, Nat.mul_add, Nat.mul_comm j k]
    omega

theorem step2_ge {x s z : Nat} (pos : 0 < z) (low : s * s ≤ x) : s ≤ step2 x z := by
  unfold step2
  by_cases h : z ≤ 2 * s
  · have := (Nat.le_div_iff_mul_le pos).mpr (Nat.le_trans (amgm h) low)
    omega
  · generalize x / z = q
    omega

/-- What a step leaves over the root, times twice where it began. -/
private theorem step2_over {x s z e : Nat} (high : x < (s + 1) * (s + 1))
    (near : z ≤ s + e ∧ s ≤ z + e) : 2 * z * (step2 x z - s) ≤ e * e + 2 * s := by
  have part : x / z * z ≤ x := Nat.div_mul_le_self ..
  have half : 2 * step2 x z ≤ z + x / z := by unfold step2; omega
  have all : 2 * z * step2 x z ≤ z * z + x := by
    have := Nat.mul_le_mul_right z half
    rw [Nat.add_mul] at this
    rw [Nat.mul_right_comm]
    omega
  have sq : z * z + s * s ≤ 2 * z * s + e * e := by
    rcases Nat.le_total z s with le | le
    · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le le
      have := Nat.mul_le_mul (show k ≤ e by omega) (show k ≤ e by omega)
      simp only [Nat.add_mul, Nat.mul_add, Nat.mul_assoc, Nat.mul_comm k z]
      omega
    · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le le
      have := Nat.mul_le_mul (show k ≤ e by omega) (show k ≤ e by omega)
      simp only [Nat.add_mul, Nat.mul_add, Nat.mul_assoc, Nat.mul_comm k s]
      omega
  rw [Nat.mul_sub]
  simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one] at high
  omega

theorem step2_first {x s z e hi : Nat} (pos : 0 < z) (high : x < (s + 1) * (s + 1)) (most : s ≤ hi)
    (near : z ≤ s + e ∧ s ≤ z + e) : step2 x z ≤ s + (e * e + 2 * hi) / (2 * z) := by
  have := (Nat.le_div_iff_mul_le (show 0 < 2 * z by omega)).mpr (show (step2 x z - s) * (2 * z) ≤ e * e + 2 * hi from
    Nat.mul_comm .. ▸ Nat.le_trans (step2_over high near) (by omega))
  omega

theorem step2_next {x s z e lo : Nat} (pos : 0 < lo) (least : lo ≤ s) (high : x < (s + 1) * (s + 1))
    (above : s ≤ z) (near : z ≤ s + e) : step2 x z ≤ s + (e * e / (2 * lo) + 1) := by
  have over := step2_over high ⟨near,by omega⟩
  by_cases h : step2 x z ≤ s
  · exact Nat.le_trans h (Nat.le_add_right ..)
  obtain ⟨k,eq⟩ : ∃ k, step2 x z - s = k + 1 := ⟨step2 x z - s - 1,by omega⟩
  rw [eq, Nat.mul_add, Nat.mul_one] at over
  have : k ≤ e * e / (2 * lo) := (Nat.le_div_iff_mul_le (by omega)).mpr (by
    have := Nat.mul_le_mul_left k (show 2 * lo ≤ 2 * z by omega)
    rw [Nat.mul_comm k (2 * z)] at this
    omega)
  omega

/-- The first guess for a number of `n + 1` bits. -/
def guess2 (n : Nat) : Nat := 2 ^ ((n + 1) / 2)

/-- Bounds of the root for that size. -/
def low2 (n : Nat) : Nat := if n % 2 = 0 then 2 ^ (n / 2) else 2 ^ (n / 2) * 181 / 128
def high2 (n : Nat) : Nat := if n % 2 = 0 then 2 ^ (n / 2) * 182 / 128 + 1 else 2 ^ (n / 2 + 1)

/-- How far from the root each step ends at most. -/
def next2 (lo e : Nat) : Nat := e * e / (2 * lo) + 1
def start2 (n : Nat) : Nat := max (guess2 n - low2 n) (high2 n - guess2 n)
def after2 (n : Nat) : Nat := (start2 n * start2 n + 2 * high2 n) / (2 * guess2 n)

/-- The root is between the bounds, no step leaves 129 bits and the last ends
    at most 1 above. -/
def ok2 (n : Nat) : Bool :=
  let lo := low2 n
  let e1 := after2 n
  let e2 := next2 lo e1
  let e3 := next2 lo e2
  let e4 := next2 lo e3
  let e5 := next2 lo e4
  decide (2 ≤ lo ∧ lo * lo ≤ 2 ^ n ∧ 2 ^ (n + 1) ≤ (high2 n + 1) * (high2 n + 1) ∧ high2 n ≤ 2 ^ 128 ∧
    guess2 n ≤ 2 ^ 128 ∧ 2 ≤ guess2 n ∧ e1 ≤ 2 ^ 128 ∧ e2 ≤ 2 ^ 128 ∧ e3 ≤ 2 ^ 128 ∧ e4 ≤ 2 ^ 128 ∧ e5 ≤ 2 ^ 128 ∧
    next2 lo e5 = 1)

theorem all_ok2 : ∀ n, n < 256 → 8 ≤ n → ok2 n = true := by decide +kernel

theorem mono {a b : Nat} (h : a * a < (b + 1) * (b + 1)) : a ≤ b := by
  by_cases c : a ≤ b
  · exact c
  · exact absurd (Nat.mul_le_mul (show b + 1 ≤ a by omega) (show b + 1 ≤ a by omega)) (by omega)

/-- info: 'Roots.all_ok2' does not depend on any axioms -/
#guard_msgs in #print axioms all_ok2

end Roots
