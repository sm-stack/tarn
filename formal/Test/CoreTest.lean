import Adder.CoreSpec
import Adder.Prelude

set_option adder.coreOnly true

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

namespace DirectReader

def legacy (n : Nat) : View Nat := do
  let mut sum := 0
  for i in [0:n] do sum := wadd sum i
  return sum

/-- error: adder.coreOnly: legacy control flow in 'DirectReader.legacy', use adder_do or Adder.Core -/
#guard_msgs in
plain_kernel legacy

def legacyBind (n : Nat) : View Nat := do
  let word ← Core.callWord n
  return wadd word 1

def mixed (n : Nat) : View Nat := Core.seq (legacyBind n) Core.ret

/-- error: adder.coreOnly: legacy control flow in 'DirectReader.legacyBind', use adder_do or Adder.Core -/
#guard_msgs in
plain_kernel mixed

def direct (n : Nat) : View Nat :=
  Core.seq Core.callSize fun size =>
  Core.seq Core.callValue fun value =>
  Core.seq (Core.callWord n) fun word =>
  Core.branch (size < n) (Core.fail [1]) (Core.hash [word, value])

plain_kernel direct
#print axioms direct.outcome

def unmarked (n : Nat) : Nat := n + 1
def bypass (n : Nat) : View Nat := Core.ret (unmarked n)
/-- error: adder_do: unsupported pure helper 'DirectReader.unmarked', mark arithmetic definitions @[adder_pure] -/
#guard_msgs in
plain_kernel bypass

def sequence (n : Nat) : View Nat :=
  Core.seq (Core.call (.ok n)) fun x =>
    Core.seq (Core.req (x != 0) [9]) fun _ => Core.ret x

plain_kernel sequence
end DirectReader
