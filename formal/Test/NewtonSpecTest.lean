import «curve-stableswap».src.Main
import Tarn.Spec

open Tarn Tarn.Surface Tarn.Spec Std.WP

set_option experimental.vcgen true

-- Keep both elaborations independent of the unchanged benchmark source.
set_option backward.do.legacy false in
def stdNewton (d coeff linear : U256) : View U256 := tarn_do_std
  let mut y : U256 := d
  let mut done := 0
  for _ in [0:255] do
    let sq ← y * y
    let num ← sq + coeff
    let twoY ← y + y
    let total ← twoY + linear
    let den ← total - d
    let next ← num / den
    done := closeEnough next.val y.val
    y := next
    if done != 0 then break
  require! done != 0
  return y
plain_kernel stdNewton

set_option backward.do.legacy true in
def legacyNewton (d coeff linear : U256) : View U256 := tarn_do_std
  let mut y : U256 := d
  let mut done := 0
  for _ in [0:255] do
    let sq ← y * y
    let num ← sq + coeff
    let twoY ← y + y
    let total ← twoY + linear
    let den ← total - d
    let next ← num / den
    done := closeEnough next.val y.val
    y := next
    if done != 0 then break
  require! done != 0
  return y
plain_kernel legacyNewton

example : legacyNewton = stdNewton := by rw [legacyNewton.stdCore, stdNewton.stdCore]
example : legacyNewton.raw = stdNewton.raw := by rfl

/-- info: 'stdNewton.stdCore' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms stdNewton.stdCore
/-- info: 'legacyNewton.stdCore' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms legacyNewton.stdCore
/-- info: 'stdNewton.outcome' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms stdNewton.outcome
/-- info: 'legacyNewton.outcome' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms legacyNewton.outcome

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
    OnSuccess (fun _ => True) (stdNewton d coeff linear) (fun y _ => ∃ prev : U256,
      prev.val * prev.val + coeff.val < 2^256 ∧
      2 * prev.val + linear.val < 2^256 ∧
      d.val < 2 * prev.val + linear.val ∧
      y.val = (prev.val * prev.val + coeff.val) / (2 * prev.val + linear.val - d.val) ∧
      y.val ≤ prev.val + 1 ∧ prev.val ≤ y.val + 1) := by
  rw [stdNewton.stdCore]
  vcgen invariants
  | inv1 => fun _ ⟨_, done⟩ _ => done = 0
  case vc1 =>
    -- Break hands the final pair to the require! and return continuation.
    rename_i prev _ _ _ _ sq hsq num hnum twoY htwo total htotal den hden y hy hclose _
    dsimp only at hsq htwo hclose ⊢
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
