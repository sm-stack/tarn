/- A contract that a test splits at a limit made up there. Its views are called
   less than its larger methods, so they leave the router first, and come back
   into the bytes that it has left. -/
import Tarn.Tx.Dispatch
import Tarn.Tx.Immutable

open Tarn hiding dispatch
open Tarn.Tx

namespace Refill

event! Mixed (indexed x : U256) (value : U256)

immutables! Config { rate : U256 }

storage! S { last : U256 }

@[external "rate()(uint256)"]
def rate : View U256 := Config.rate

@[external "last()(uint256)"]
def last : View U256 := S.last.get

@[external "mix(uint256,uint256)(uint256)"]
def mix (x y : U256) : Tx U256 := do
  let rate ← Config.rate
  let a ← x * rate
  let b ← y + a
  let c ← b * b
  let d ← c - x
  Mixed.emit x d
  let e ← d / y
  S.last.set e
  return e

@[external "fold(uint256)(uint256)"]
def fold (n : U256) : Tx U256 := do
  let mut out : U256 := n
  for i in [0:4] do
    out ← out * n
    out ← out + (.ofNat i : U256)
  Mixed.emit n out
  return out

tx_dispatch dispatch [rate, last, mix, fold]

end Refill
