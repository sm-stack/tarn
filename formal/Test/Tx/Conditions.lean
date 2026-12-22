/- What `Core.req` and `if` take as a condition, and what they refuse by
   name. The equations say that the graph tests what the source does. The
   bytes of such tests are checked in tests/deployer. -/
import Tarn.Tx.Dispatch

namespace Conditions
open Tarn hiding dispatch
open Tarn.Tx

storage! Book { a : U256, paused : Bool, owner : Address }

@[external "differ(uint256,uint256)(uint256)"]
def differ (x y : U256) : Tx (List Nat) := tarn_do
  Core.req (x.val ≠ y.val) []
  Core.req (x.val ≠ 0) []
  return [x.val]

@[external "refuse(uint256,uint256)(uint256)"]
def refuse (x y : U256) : Tx (List Nat) := tarn_do
  Core.req (¬ x.val < y.val) []
  Core.req (!decide (x.val = 0)) []
  return [x.val]

@[external "join(uint256,uint256)(uint256)"]
def join (x y : U256) : Tx (List Nat) := tarn_do
  let s ← caller
  let o ← Book.owner.get
  let p ← Book.paused.get
  Core.req (s = o.val ∨ x.val = 0) []
  Core.req (!p || decide (x.val > y.val)) []
  Core.req (x.val ≥ y.val ∧ ¬ (x.val = 7 ∨ y.val = 0)) []
  Core.req (!(p && decide (x.val ≤ 5))) []
  Book.a.set x
  return [x.val]

@[external "pick(uint256,uint256)(uint256)"]
def pick (x y : U256) : Tx (List Nat) := tarn_do
  let p ← Book.paused.get
  if x.val < y.val then
    Book.a.set y
    return [1]
  else if x.val ≠ y.val ∧ y.val ≠ 0 then return [2]
  else if p || decide (x.val = 9) then return [3]
  else if !p then return [4]
  else throw []

set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

tx_dispatch dispatch [differ, refuse, join, pick]

/-- info: 'Conditions.dispatch.stdCore' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms dispatch.stdCore

@[external "same(uint256,uint256)(uint256)"]
def same (x y : U256) : Tx (List Nat) := tarn_do
  Core.req (x.val == y.val) []
  return [x.val]

/-- error: a condition compares words, or joins such tests with `!`, `||` and `&&`, not -/
#guard_msgs (substring := true) in
tx_dispatch beq [same]

@[external "implies(uint256,uint256)(uint256)"]
def implies (x y : U256) : Tx (List Nat) := tarn_do
  Core.req (decide (x.val = 0 → y.val = 0)) []
  return [x.val]

/-- error: the reader cannot read -/
#guard_msgs (substring := true) in
tx_dispatch arrow [implies]

end Conditions
