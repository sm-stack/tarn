import Adder.CoreSpec

open Adder Adder.Core Adder.Surface Std.Do

-- Std.Do's generator is still named mvcgen in 4.36.
set_option linter.deprecated.syntax false in
theorem cappedCounter (cap n : Nat) :
    ⦃⌜True⌝⦄
    (forLoop n 0 (fun i s => branch (i < cap) (ret (.cont (s+1))) (ret (.brk s))) : View Nat)
    ⦃⇓ s => ⌜s = min cap n⌝⦄ := by
  let inv : Nat → Nat → Assertion Shape := fun i s => ⌜s = i ∧ i ≤ cap⌝
  apply Triple.of_entails_wp
  apply SPred.entails.trans (Q := inv 0 0)
  · exact fun _ _ => ⟨rfl, Nat.zero_le _⟩
  apply forLoop_spec (inv := inv)
  · intro i s hi
    unfold inv
    by_cases h : i < cap <;> simp only [branch, h, ↓reduceIte] <;> mvcgen <;> omega
  · intro s cd h
    change s = n ∧ n ≤ cap at h
    change s = min cap n
    omega

#print axioms cappedCounter
