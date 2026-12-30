/- A table of 11 methods in which one has the selector 0, with a `receive` and a
   `fallback` that ask of other words whether they are 0. The reader has the test
   of that method as an `iszero`. The build finds all of them by halves. -/
import Tarn

open Tarn hiding dispatch
open Tarn.Tx

namespace Zero

error! NoBase

storage! S {
  base : U256,
  paid : U256,
  notes : Mapping U256 U256
}

def base : Tx U256 := S.base.get

def setBase (x : U256) : Tx Unit := S.base.set x

def note (at_ : U256) : Tx U256 := S.notes.get at_

def put (at_ value : U256) : Tx Unit := S.notes.set at_ value

def twice (x : U256) : Tx U256 := tarn_do
  return ← x + x

/-- Its selector is 0x00000000. -/
def wycpnbqcyf : Tx U256 := tarn_do
  let old ← S.base.get
  let new ← old + (1 : U256)
  S.base.set new
  return new

def paid : Tx U256 := S.paid.get

def either (at_ : U256) : Tx U256 := do
  if (← S.notes.get at_) = 0 then S.base.get else return at_

def clear (at_ : U256) : Tx Unit := S.notes.set at_ 0

def less (x y : U256) : Tx U256 := tarn_do
  return ← x - y

def same (x : U256) : Tx U256 := do return x

def pay : Tx (List Nat) := tarn_do
  let amount ← received
  let old ← S.paid.get
  let new ← old + amount
  S.paid.set new
  return []

/-- The base, or a revert where it is 0. -/
def other : Tx (List Nat) := tarn_do
  let base ← S.base.get
  if base = 0 then throw NoBase
  return [base.val]

contract dispatch [base "base()(uint256)", setBase "setBase(uint256)()", note "note(uint256)(uint256)", put "put(uint256,uint256)()", twice "twice(uint256)(uint256)", wycpnbqcyf "wycpnbqcyf()(uint256)", paid "paid()(uint256)", either "either(uint256)(uint256)", clear "clear(uint256)()", less "less(uint256,uint256)(uint256)", same "same(uint256)(uint256)"] receive pay fallback other

end Zero
