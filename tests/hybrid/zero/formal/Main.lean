/- A table of 11 methods in which one has the selector 0, with a `receive` and a
   `fallback` that ask of other words whether they are 0. The reader has the test
   of that method as an `iszero`. The build finds all of them by halves. -/
import Tarn.Tx.Dispatch

open Tarn hiding dispatch
open Tarn.Tx

namespace Zero

error! NoBase

storage! S {
  base : U256,
  paid : U256,
  notes : Mapping U256 U256
}

@[external "base()(uint256)"]
def base : Tx U256 := S.base.get

@[external "setBase(uint256)()"]
def setBase (x : U256) : Tx Unit := S.base.set x

@[external "note(uint256)(uint256)"]
def note (at_ : U256) : Tx U256 := S.notes.get at_

@[external "put(uint256,uint256)()"]
def put (at_ value : U256) : Tx Unit := S.notes.set at_ value

@[external "twice(uint256)(uint256)"]
def twice (x : U256) : Tx U256 := tarn_do
  return ← x + x

/-- Its selector is 0x00000000. -/
@[external "wycpnbqcyf()(uint256)"]
def wycpnbqcyf : Tx U256 := tarn_do
  let old ← S.base.get
  let new ← old + (1 : U256)
  S.base.set new
  return new

@[external "paid()(uint256)"]
def paid : Tx U256 := S.paid.get

@[external "either(uint256)(uint256)"]
def either (at_ : U256) : Tx U256 := do
  if (← S.notes.get at_) = 0 then S.base.get else return at_

@[external "clear(uint256)()"]
def clear (at_ : U256) : Tx Unit := S.notes.set at_ 0

@[external "less(uint256,uint256)(uint256)"]
def less (x y : U256) : Tx U256 := tarn_do
  return ← x - y

@[external "same(uint256)(uint256)"]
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

tx_dispatch dispatch [base, setBase, note, put, twice, wycpnbqcyf, paid, either, clear, less, same] receive pay fallback other

end Zero
