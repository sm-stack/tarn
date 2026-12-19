import Tarn.CoreSpec
import Tarn.Prelude

open Tarn Tarn.Core Tarn.Surface Std.WP

set_option experimental.vcgen true

theorem cappedCounter (cap n : Nat) :
    ⦃fun _ => True⦄
    (forLoop n 0 (fun i s => branch (i < cap) (ret (.cont (s+1))) (ret (.brk s))) : Pure Nat)
    ⦃fun s _ => s = min cap n⦄ := by
  vcgen invariants
  | inv1 => fun i s _ => s = i ∧ i ≤ cap
  all_goals omega

/-- info: 'cappedCounter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms cappedCounter

-- Stop at the first even count or exhaust the budget.
def countToEven (n : Nat) : Pure U256 := tarn_do
  let mut y : U256 := 0
  for _ in [0:n] do
    y ← y + 1
    let r ← y % 2
    if r.val == 0 then break
  require! y.val != 0
  return y

run_cmd do discard <| Tarn.Read.StdDo.equation ``countToEven

theorem countToEven_spec (n : Nat) :
    ⦃fun _ => 0 < n⦄ countToEven n ⦃fun y _ => y.val = min n 2⦄ := by
  rw [countToEven.stdCore]
  vcgen invariants
  | inv1 => fun i y _ => y.val = i ∧ i < 2
  all_goals simp_all [show (1 : U256).val = 1 from rfl, show (2 : U256).val = 2 from rfl] <;> omega

/-- info: 'countToEven_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms countToEven_spec

namespace DirectReader

def legacy (n : Nat) : Pure Nat := do
  let mut sum := 0
  for i in [0:n] do sum := wadd sum i
  return sum

/-- error: legacy do-loop/ForIn is unsupported in 'DirectReader.legacy', use tarn_do -/
#guard_msgs in
plain_kernel legacy

def legacyBind (n : Nat) : Pure Nat := do
  let word ← Core.callWord n
  return wadd word 1

def mixed (n : Nat) : Pure Nat := Core.seq (legacyBind n) Core.ret

plain_kernel mixed

def direct (n : Nat) : Pure Nat :=
  Core.seq Core.callSize fun size =>
  Core.seq Core.callValue fun value =>
  Core.seq (Core.callWord n) fun word =>
  Core.branch (size < n) (Core.fail [1]) (Core.hash [word, value])

plain_kernel direct
#print axioms direct.outcome

def increment (n : Nat) : Nat := wadd n 1
def ordinary (n : Nat) : Pure Nat := Core.ret (increment n)
plain_kernel ordinary

def unsupported (n : Nat) : Nat := Nat.succ n
def bypass (n : Nat) : Pure Nat := Core.ret (unsupported n)
/-- error: tarn_do: 'DirectReader.unsupported' uses unsupported pure helper 'Nat.succ' -/
#guard_msgs in
plain_kernel bypass

def sequence (n : Nat) : Pure Nat :=
  Core.seq (Core.call (.ok n)) fun x =>
    Core.seq (Core.req (x != 0) [9]) fun _ => Core.ret x

plain_kernel sequence
end DirectReader
