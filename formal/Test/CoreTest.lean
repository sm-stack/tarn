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
