/- A contract that a test splits at a limit made up there. A facet's code has no
   CODECOPY, so the method that reads a table stays in the router however seldom
   it is called, and the table with it, before the immutable word that a method
   in the facet reads. -/
import Tarn.Tx.Constructor
import Tarn.Surface.Table

open Tarn hiding dispatch
open Tarn.Tx Tarn.Surface

namespace Split

event! Mixed (indexed x : U256) (value : U256)

immutables! Config { rate : U256 }

table! alphabet : Array Nat :=
  ("ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/".toList.map Char.toNat).toArray

@[external "letter(uint256)(uint256)"]
def letter (x : U256) : Tx U256 := do
  return .ofNat (← Core.tableGet alphabet (x &&& 63).val)

@[external "mix(uint256,uint256)(uint256)"]
def mix (x y : U256) : Tx U256 := do
  let rate ← Config.rate
  let a ← x * rate
  let b ← y + a
  let c ← b * b
  let d ← c - x
  Mixed.emit x d
  let e ← d / y
  Mixed.emit y e
  return e

@[external "fold(uint256)(uint256)"]
def fold (n : U256) : Tx U256 := do
  let mut out : U256 := n
  for i in [0:4] do
    out ← out * n
    out ← out + (.ofNat i : U256)
  Mixed.emit n out
  return out

tx_dispatch dispatch [letter,mix,fold]

def construct (rate : U256) : Tx (List Nat) := do
  return Config.words rate

tx_constructor create := construct

end Split
