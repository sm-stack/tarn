/- A contract that a test splits at a limit made up there, whose first method
   has the selector 0. The Makefile builds it again with that method inside the
   table. -/
import Tarn

open Tarn hiding dispatch
open Tarn.Tx

namespace Split

event! Mixed (indexed x : U256) (value : U256)

immutables! Config { rate : U256 }

/-- Its selector is 0x00000000. -/
def wycpnbqcyf : Tx U256 := do
  let rate ← Config.rate
  let a ← rate * rate
  let b ← a + rate
  Mixed.emit rate b
  let c ← b * a
  Mixed.emit b c
  return c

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

def fold (n : U256) : Tx U256 := do
  let mut out : U256 := n
  for i in [0:4] do
    out ← out * n
    out ← out + (.ofNat i : U256)
  Mixed.emit n out
  return out

contract dispatch [wycpnbqcyf "wycpnbqcyf()(uint256)", mix "mix(uint256,uint256)(uint256)", fold "fold(uint256)(uint256)"]

def construct (rate : U256) : Tx (List Nat) := do
  return Config.words rate

tx_constructor create := construct

end Split
