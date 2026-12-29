/- A table without a fallback whose last method goes several ways: an `if` with a
   return, and a loop with a `break` and an `if` in its turn. The build finds the
   methods by halves of their selectors, this one too. -/
import Tarn.Tx.Dispatch

open Tarn hiding dispatch
open Tarn.Tx

namespace Last

storage! S {
  base : U256,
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

/-- Two ways as well, inside of the table. -/
@[external "either(uint256)(uint256)"]
def either (at_ : U256) : Tx U256 := do
  if (← S.notes.get at_) = 0 then S.base.get else return at_

@[external "twice(uint256)(uint256)"]
def twice (x : U256) : Tx U256 := tarn_do
  return ← x + x

/-- `x` to the `n`, modulo 2^256. -/
@[external "power(uint256,uint256)(uint256)"]
def power (x n : U256) : Tx U256 := tarn_do
  if x = 0 then return (if n = 0 then 1 else 0)
  let mut x := x
  let mut n := n
  let mut z : U256 := 1
  for _ in [0:256] do
    if n = 0 then break
    if wand n.val 1 = 1 then
      z := Word256.ofNat (wmul z.val x.val)
    x := Word256.ofNat (wmul x.val x.val)
    n := Word256.ofNat (wshr 1 n.val)
  return z

tx_dispatch dispatch [base, setBase, note, put, either, twice, power]

end Last
