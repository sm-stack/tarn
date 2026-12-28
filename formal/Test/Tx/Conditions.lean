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

/-! ### Tests of flags

What these compute is run in tests/flags. -/

@[external "same(uint256,uint256)(uint256)"]
def same (x y : U256) : Tx (List Nat) := tarn_do
  let p ← Book.paused.get
  Core.req (p == decide (x.val = y.val)) []
  Core.req (p ≠ decide (x < y) ∧ (true = p)) []
  if p = (x ≠ 0 && y != 3) then return [x.val]
  return [y.val]

@[external "chosen(uint256,uint256)(uint256)"]
def chosen (x y : U256) : Tx (List Nat) := tarn_do
  let p ← Book.paused.get
  Core.req (if p then x < y else y < x) []
  Core.req (!(if x < 9 then p else y != 3) || y == 7) []
  if (if p then x < 5 else (if y < 5 then p else !p)) ∧ x ≠ 2 then return [x.val]
  return [y.val]

/-- What is decided is no node of the graph. -/
@[external "decided(uint256,uint256)(uint256)"]
def decided (x y : U256) : Tx (List Nat) := tarn_do
  Core.req true []
  Core.req (false || x ≠ 0) []
  if (true == false) ∨ x = 3 ∧ True then Core.req (y ≠ 4 && !true) []
  if !false then return [x.val] else return [y.val]

tx_dispatch flags [same, chosen, decided]

/-- info: 'Conditions.flags.stdCore' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms flags.stdCore

@[external "plain(uint256,uint256)(uint256)"]
def plain (x _ : U256) : Tx (List Nat) := tarn_do
  Core.req (x ≠ 0) []
  if x = 3 then throw []
  return [x.val]

tx_dispatch decidedAlone [decided]
tx_dispatch plainAlone [plain]

-- The two differ in the selector alone.
example : decidedAlone.read.body = plainAlone.read.body := rfl
example : decidedAlone.read.nodes.length = plainAlone.read.nodes.length := rfl

@[external "taken(uint256,uint256)(uint256)"]
def taken (x y : U256) : Tx (List Nat) := tarn_do
  let p ← Book.paused.get
  Core.req (match p with | true => decide (x < y) | false => decide (y < x)) []
  return [x.val]

/-- error: a condition compares words, or joins such tests with `!`, `||` and `&&`, not -/
#guard_msgs (substring := true) in
tx_dispatch cases_ [taken]

@[external "implies(uint256,uint256)(uint256)"]
def implies (x y : U256) : Tx (List Nat) := tarn_do
  Core.req (decide (x.val = 0 → y.val = 0)) []
  return [x.val]

/-- error: the reader cannot read -/
#guard_msgs (substring := true) in
tx_dispatch arrow [implies]

/-! ### What the reader says of each method -/

/-- `y` has no name in what follows: the proof is of its value. -/
@[external "lost(uint256,uint256)(uint256)"]
def lost (x _ : U256) : Tx U256 := do
  let y : U256 := Word256.ofNat (wxor x.val 3)
  let z : { n : U256 // n = Word256.ofNat (wxor x.val (1 + 2)) } := ⟨y,rfl⟩
  Book.a.set z.1
  return ← y + z.1

/-- lets written out: 1 [y] -/
#guard_msgs (substring := true) in
set_option trace.Tarn.reader true in
tx_dispatch traced [plain, lost]

#guard_msgs in
tx_dispatch untraced [plain, lost]

/-- For `Test.Tx.Frontend`: a helper of another file. -/
def next (x : U256) : Tx U256 := tarn_do
  let y ← x + (1 : U256)
  return y

end Conditions
