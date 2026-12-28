-- SPDX-License-Identifier: MIT
/- That six steps of Newton's method from the first guess of `sqrt`, and five
   from that of `cbrt`, end at the root rounded down or one above it, for every
   word. On natural numbers: RootsProof.lean says that no step wraps.

   A step never ends below the root. How far above it ends is the square of
   how far it began, over twice the root, plus 1. So a word is as good as
   any other of its size in bits, and the kernel runs the bounds of each size. -/

namespace Roots

/-! ### Square roots -/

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

/-! ### Cube roots -/

/-- A step for the cube root of `x`. -/
def step3 (x z : Nat) : Nat := (x / (z * z) + z + z) / 3

private theorem amgm3 {s z : Nat} (h : 2 * z ≤ 3 * s) : (3 * s - 2 * z) * (z * z) ≤ s * s * s := by
  rcases Nat.le_total z s with le | le
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le le
    rw [show 3 * (z + k) - 2 * z = z + 3 * k by omega]
    have : (z + k) * (z + k) * (z + k) = (z + 3 * k) * (z * z) + (3 * (z * (k * k)) + k * (k * k)) := by
      simp only [Nat.add_mul, Nat.mul_add, Nat.mul_assoc, Nat.mul_comm k z, Nat.mul_left_comm k z]
      omega
    omega
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le le
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show 2 * k ≤ s by omega)
    rw [show 3 * (2 * k + j) - 2 * (2 * k + j + k) = j by omega]
    have : (2 * k + j) * (2 * k + j) * (2 * k + j) =
        j * ((2 * k + j + k) * (2 * k + j + k)) + (8 * (k * (k * k)) + 3 * (k * (k * j))) := by
      simp only [Nat.add_mul, Nat.mul_add, Nat.mul_assoc, Nat.mul_comm j k, Nat.mul_left_comm j k, Nat.mul_left_comm k 2, Nat.mul_left_comm j 2]
      omega
    omega

theorem step3_ge {x s z : Nat} (pos : 0 < z) (low : s * s * s ≤ x) : s ≤ step3 x z := by
  unfold step3
  by_cases h : 2 * z ≤ 3 * s
  · have := (Nat.le_div_iff_mul_le (Nat.mul_pos pos pos)).mpr (Nat.le_trans (amgm3 h) low)
    omega
  · generalize x / (z * z) = q
    omega

/-- What three times a step leaves over three times the root, times the square
    of where it began. -/
private theorem step3_over {x s z e : Nat} (high : x < (s + 1) * (s + 1) * (s + 1))
    (near : z ≤ s + e ∧ s ≤ z + e) :
    (3 * step3 x z - 3 * s) * (z * z) ≤ e * e * (2 * z + s) + 3 * (s * s) + 3 * s := by
  have part : x / (z * z) * (z * z) ≤ x := Nat.div_mul_le_self ..
  have third : 3 * step3 x z ≤ x / (z * z) + 2 * z := by unfold step3; omega
  have all : 3 * step3 x z * (z * z) ≤ x + 2 * z * (z * z) := by
    have := Nat.mul_le_mul_right (z * z) third
    rw [Nat.add_mul] at this
    omega
  have cube : 2 * z * (z * z) + s * s * s ≤ 3 * s * (z * z) + e * e * (2 * z + s) := by
    rcases Nat.le_total z s with le | le
    · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le le
      have := Nat.mul_le_mul_right (2 * z + (z + k)) (Nat.mul_le_mul (show k ≤ e by omega) (show k ≤ e by omega))
      have : 2 * z * (z * z) + (z + k) * (z + k) * (z + k) = 3 * (z + k) * (z * z) + k * k * (2 * z + (z + k)) := by
        simp only [Nat.add_mul, Nat.mul_add, Nat.mul_assoc, Nat.mul_comm k z, Nat.mul_left_comm k z, Nat.mul_left_comm k 2]
        omega
      omega
    · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le le
      have := Nat.mul_le_mul_right (2 * (s + k) + s) (Nat.mul_le_mul (show k ≤ e by omega) (show k ≤ e by omega))
      have : 2 * (s + k) * ((s + k) * (s + k)) + s * s * s = 3 * s * ((s + k) * (s + k)) + k * k * (2 * (s + k) + s) := by
        simp only [Nat.add_mul, Nat.mul_add, Nat.mul_assoc, Nat.mul_comm k s, Nat.mul_left_comm k s, Nat.mul_left_comm k 2]
        omega
      omega
  have next : (s + 1) * (s + 1) * (s + 1) = s * s * s + 3 * (s * s) + 3 * s + 1 := by
    simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
    omega
  rw [Nat.sub_mul]
  omega

theorem step3_first {x s z e hi : Nat} (pos : 0 < z) (high : x < (s + 1) * (s + 1) * (s + 1)) (most : s ≤ hi)
    (near : z ≤ s + e ∧ s ≤ z + e) :
    step3 x z ≤ s + (e * e * (2 * z + hi) + 3 * (hi * hi) + 3 * hi) / (3 * (z * z)) := by
  have over := step3_over high near
  have a := Nat.mul_le_mul_left (e * e) (show 2 * z + s ≤ 2 * z + hi by omega)
  have b := Nat.mul_le_mul most most
  have := (Nat.le_div_iff_mul_le (show 0 < 3 * (z * z) from Nat.mul_pos (by decide) (Nat.mul_pos pos pos))).mpr
    (show (step3 x z - s) * (3 * (z * z)) ≤ e * e * (2 * z + hi) + 3 * (hi * hi) + 3 * hi by
      rw [← Nat.mul_assoc, Nat.mul_comm (step3 x z - s) 3, Nat.mul_sub]
      omega)
  omega

theorem step3_next {x s z e lo : Nat} (pos : 3 < lo) (least : lo ≤ s) (high : x < (s + 1) * (s + 1) * (s + 1))
    (above : s ≤ z) (near : z ≤ s + e) : step3 x z ≤ s + (e * e / lo + 1) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le above
  have over := step3_over (z := s + k) (e := k) high ⟨by omega,by omega⟩
  by_cases h : step3 x (s + k) ≤ s
  · exact Nat.le_trans h (Nat.le_add_right ..)
  obtain ⟨t,eq⟩ : ∃ t, step3 x (s + k) = s + (t + 1) := ⟨step3 x (s + k) - s - 1,by omega⟩
  rw [eq, show 3 * (s + (t + 1)) - 3 * s = 3 * t + 3 by omega] at over
  -- Both sides divided by where the step began.
  have few : t * (s + k) ≤ k * k := by
    by_cases z : k = 0
    · subst z
      simp only [Nat.add_zero, Nat.zero_mul, Nat.zero_add, Nat.add_mul] at over ⊢
      have : t = 0 := by
        by_cases c : t = 0
        · exact c
        have a := Nat.mul_le_mul_right (s * s) (show 3 ≤ 3 * t by omega)
        have b := Nat.mul_le_mul_right s (show 4 ≤ s by omega)
        omega
      simp [this]
    · refine Nat.le_of_mul_le_mul_left (c := 3 * (s + k)) ?_ (by omega)
      have a : k * k * (2 * (s + k) + s) ≤ k * k * (3 * (s + k)) := Nat.mul_le_mul_left _ (by omega)
      have b : s * s + s ≤ (s + k) * (s + k) := by
        have := Nat.mul_le_mul_left s (show 1 ≤ k by omega)
        simp only [Nat.add_mul, Nat.mul_add, Nat.mul_comm k s]
        omega
      have c : 3 * (s + k) * (t * (s + k)) = 3 * t * ((s + k) * (s + k)) := by
        simp only [Nat.mul_assoc, Nat.mul_left_comm (s + k) t]
      rw [c, Nat.mul_comm (3 * (s + k))]
      rw [Nat.add_mul] at over
      omega
  have : t ≤ e * e / lo := (Nat.le_div_iff_mul_le (by omega)).mpr (by
    have := Nat.mul_le_mul_left t (show lo ≤ s + k by omega)
    have := Nat.mul_le_mul (show k ≤ e by omega) (show k ≤ e by omega)
    omega)
  omega

/-- The first guess for a number of `n + 1` bits. -/
def guess3 (n : Nat) : Nat := ((n + 2) % 3 * 26 + 90) * 2 ^ ((n + 2) / 3) / 128

/-- Bounds of the root for that size, from those of the roots of 2 and 4. -/
def low3 (n : Nat) : Nat := 2 ^ (n / 3) * (if n % 3 = 0 then 1024 else if n % 3 = 1 then 1290 else 1625) / 1024
def high3 (n : Nat) : Nat := 2 ^ (n / 3) * (if n % 3 = 0 then 1291 else if n % 3 = 1 then 1626 else 2048) / 1024 + 1

def next3 (lo e : Nat) : Nat := e * e / lo + 1
def start3 (n : Nat) : Nat := max (guess3 n - low3 n) (high3 n - guess3 n)
def after3 (n : Nat) : Nat :=
  (start3 n * start3 n * (2 * guess3 n + high3 n) + 3 * (high3 n * high3 n) + 3 * high3 n) / (3 * (guess3 n * guess3 n))

def ok3 (n : Nat) : Bool :=
  let lo := low3 n
  let e1 := after3 n
  let e2 := next3 lo e1
  let e3 := next3 lo e2
  let e4 := next3 lo e3
  decide (4 ≤ lo ∧ lo * lo * lo ≤ 2 ^ n ∧ 2 ^ (n + 1) ≤ (high3 n + 1) * (high3 n + 1) * (high3 n + 1) ∧ high3 n ≤ 2 ^ 88 ∧
    guess3 n ≤ 2 ^ 88 ∧ 2 ≤ guess3 n ∧ e1 ≤ 2 ^ 88 ∧ e2 ≤ 2 ^ 88 ∧ e3 ≤ 2 ^ 88 ∧ e4 ≤ 2 ^ 88 ∧
    next3 lo e4 = 1)

theorem all_ok3 : ∀ n, n < 256 → 9 ≤ n → ok3 n = true := by decide +kernel

theorem mono3 {a b : Nat} (h : a * a * a < (b + 1) * (b + 1) * (b + 1)) : a ≤ b := by
  by_cases c : a ≤ b
  · exact c
  · have := Nat.mul_le_mul (show b + 1 ≤ a by omega) (show b + 1 ≤ a by omega)
    exact absurd (Nat.mul_le_mul this (show b + 1 ≤ a by omega)) (by omega)

/-- info: 'Roots.all_ok3' does not depend on any axioms -/
#guard_msgs in #print axioms all_ok3

end Roots
