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

/-- Words and addresses, compared as they are. -/
@[external "typed(uint256,uint256)(uint256)"]
def typed (x y : U256) : Tx U256 := tarn_do
  let sender ← caller
  let owner ← Book.owner.get
  Core.req (owner = Address.ofWord sender ∨ owner = 0) []
  Core.req (x ≠ y && !(x == 7) && y != 0) []
  if x > 100 then throw (callData 1 [])
  if owner > 5 then
    Book.a.set y
  if x ≤ y then return x
  else if 3 < y ∧ y ≥ 4 then return y
  else return 0

tx_dispatch dispatch [differ, refuse, join, pick, typed]

/-- info: 'Conditions.dispatch.stdCore' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms dispatch.stdCore

@[external "same(uint256,uint256)(uint256)"]
def same (x y : U256) : Tx (List Nat) := tarn_do
  let p ← Book.paused.get
  Core.req (p == decide (x.val = y.val)) []
  return [x.val]

/-- error: a condition compares words, or joins such tests with `!`, `||` and `&&`, not -/
#guard_msgs (substring := true) in
tx_dispatch flags [same]

@[external "implies(uint256,uint256)(uint256)"]
def implies (x y : U256) : Tx (List Nat) := tarn_do
  Core.req (decide (x.val = 0 → y.val = 0)) []
  return [x.val]

/-- error: the reader cannot read -/
#guard_msgs (substring := true) in
tx_dispatch arrow [implies]

/-- For `Test.Tx.Frontend`: a helper of another file. -/
def next (x : U256) : Tx U256 := tarn_do
  let y ← x + (1 : U256)
  return y

end Conditions
