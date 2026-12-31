/- What `Core.req` and `if` take as a condition, and what they refuse by
   name. The equations say that the graph tests what the source does. The
   bytes of such tests are checked in tests/deployer. -/
import Tarn

namespace Conditions
open Tarn hiding dispatch
open Tarn.Tx

storage! Book { a : U256, paused : Bool, owner : Address }

def differ (x y : U256) : Tx (List Nat) := tarn_do
  Core.req (x.val ≠ y.val) []
  Core.req (x.val ≠ 0) []
  return [x.val]

def refuse (x y : U256) : Tx (List Nat) := tarn_do
  Core.req (¬ x.val < y.val) []
  Core.req (!decide (x.val = 0)) []
  return [x.val]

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

contract dispatch [differ "differ(uint256,uint256)(uint256)", refuse "refuse(uint256,uint256)(uint256)", join "join(uint256,uint256)(uint256)", pick "pick(uint256,uint256)(uint256)", typed "typed(uint256,uint256)(uint256)"]

/-- info: 'Conditions.dispatch.stdCore' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms dispatch.stdCore

/-! ### Tests of flags

What these compute is run in tests/flags. -/

def same (x y : U256) : Tx (List Nat) := tarn_do
  let p ← Book.paused.get
  Core.req (p == decide (x.val = y.val)) []
  Core.req (p ≠ decide (x < y) ∧ (true = p)) []
  if p = (x ≠ 0 && y != 3) then return [x.val]
  return [y.val]

def chosen (x y : U256) : Tx (List Nat) := tarn_do
  let p ← Book.paused.get
  Core.req (if p then x < y else y < x) []
  Core.req (!(if x < 9 then p else y != 3) || y == 7) []
  if (if p then x < 5 else (if y < 5 then p else !p)) ∧ x ≠ 2 then return [x.val]
  return [y.val]

/-- What is decided is no node of the graph. -/
def decided (x y : U256) : Tx (List Nat) := tarn_do
  Core.req true []
  Core.req (false || x ≠ 0) []
  if (true == false) ∨ x = 3 ∧ True then Core.req (y ≠ 4 && !true) []
  if !false then return [x.val] else return [y.val]

contract flags [same "same(uint256,uint256)(uint256)", chosen "chosen(uint256,uint256)(uint256)", decided "decided(uint256,uint256)(uint256)"]

/-- info: 'Conditions.flags.stdCore' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms flags.stdCore

def plain (x _ : U256) : Tx (List Nat) := tarn_do
  Core.req (x ≠ 0) []
  if x = 3 then throw []
  return [x.val]

contract decidedAlone [decided "decided(uint256,uint256)(uint256)"]
contract plainAlone [plain "plain(uint256,uint256)(uint256)"]

-- The two differ in the selector alone.
example : decidedAlone.read.body = plainAlone.read.body := rfl
example : decidedAlone.read.nodes.length = plainAlone.read.nodes.length := rfl

def taken (x y : U256) : Tx (List Nat) := tarn_do
  let p ← Book.paused.get
  Core.req (match p with | true => decide (x < y) | false => decide (y < x)) []
  return [x.val]

/-- error: a condition compares words, or joins such tests with `!`, `||` and `&&`, not -/
#guard_msgs (substring := true) in
contract cases_ [taken "taken(uint256,uint256)(uint256)"]

def implies (x y : U256) : Tx (List Nat) := tarn_do
  Core.req (decide (x.val = 0 → y.val = 0)) []
  return [x.val]

/-- error: the reader cannot read -/
#guard_msgs (substring := true) in
contract arrow [implies "implies(uint256,uint256)(uint256)"]

/-! ### What the reader says of each method -/

/-- `y` has no name in what follows: the proof is of its value. -/
def lost (x _ : U256) : Tx U256 := do
  let y : U256 := Word256.ofNat (wxor x.val 3)
  let z : { n : U256 // n = Word256.ofNat (wxor x.val (1 + 2)) } := ⟨y,rfl⟩
  Book.a.set z.1
  return ← y + z.1

/-- lets written out: 1 [y] -/
#guard_msgs (substring := true) in
set_option trace.Tarn.reader true in
contract traced [plain "plain(uint256,uint256)(uint256)", lost "lost(uint256,uint256)(uint256)"]

#guard_msgs in
contract untraced [plain "plain(uint256,uint256)(uint256)", lost "lost(uint256,uint256)(uint256)"]

/-- For `Test.Tx.Frontend`: a helper of another file. -/
def next (x : U256) : Tx U256 := tarn_do
  let y ← x + (1 : U256)
  return y

end Conditions
