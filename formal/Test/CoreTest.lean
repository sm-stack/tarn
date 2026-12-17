import Adder.CoreSpec

open Adder Adder.Core Adder.Surface Std.Do

-- Std.Do's generator is still named mvcgen in 4.36.
set_option linter.deprecated.syntax false in
theorem cappedCounter (cap n : Nat) :
    ⦃⌜True⌝⦄
    (forLoop n 0 (fun i s => branch (i < cap) (ret (.cont (s+1))) (ret (.brk s))) : View Nat)
    ⦃⇓ s => ⌜s = min cap n⌝⦄ := by
  mvcgen invariants
  | inv1 => fun i s => ⌜s = i ∧ i ≤ cap⌝
  case vc1 => exact ⟨trivial, Nat.zero_le _⟩
  all_goals intros; omega

#print axioms cappedCounter
