import «curve-stableswap».src.Main
import Adder.CoreSpec

open Adder Adder.Surface Std.WP

set_option experimental.vcgen true

-- The selected subtraction is always in the non-wrapping direction.
private theorem closeEnough_sound (y prev : U256) (h : (closeEnough y.val prev.val != 0) = true) :
    y.val ≤ prev.val + 1 ∧ prev.val ≤ y.val + 1 := by
  by_cases lt : y.val < prev.val
  · simp [closeEnough, wlt, choose, lt, Checked.wsub_val (Nat.le_of_lt lt)] at h
    omega
  · simp [closeEnough, wlt, choose, lt, Checked.wsub_val (Nat.le_of_not_lt lt)] at h
    omega

/-- Every successful return is the exact, converged result of the final Newton step.
    Arithmetic panics and exhaustion of the iteration budget are permitted. -/
theorem newton_spec (d coeff linear : U256) :
    ⦃fun _ => True⦄ newton d coeff linear ⦃fun y _ => ∃ prev : U256,
      prev.val * prev.val + coeff.val < 2^256 ∧
      2 * prev.val + linear.val < 2^256 ∧
      d.val < 2 * prev.val + linear.val ∧
      y.val = (prev.val * prev.val + coeff.val) / (2 * prev.val + linear.val - d.val) ∧
      y.val ≤ prev.val + 1 ∧ prev.val ≤ y.val + 1; fun _ => True⦄ := by
  unfold newton
  vcgen invariants
  | inv1 => fun _ ⟨_, done⟩ _ => done = 0
  case vc1 =>
    -- Break hands the final pair to the require! and return continuation.
    vcgen
    rename_i prev _ _ _ _ sq hsq num hnum twoY htwo total htotal den hden y hy done hclose _
    refine ⟨prev, ?_, ?_, ?_, ?_, closeEnough_sound y prev hclose⟩
    · rw [← hsq, ← hnum]
      exact num.bound
    · rw [Nat.two_mul, ← htwo, ← htotal]
      exact total.bound
    · omega
    · rw [Nat.two_mul, ← htwo, ← htotal, ← hsq, ← hnum, ← hden.2, hy.2]
  case vc2 =>
    rename_i h
    simpa using h
  case vc3 =>
    -- Exhaustion leaves done zero, so the final require! must revert.
    simp_all

/-- info: 'newton_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms newton_spec
