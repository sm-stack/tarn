/- A fixed zero-initialized table, a dynamic index, and a short word loop. -/
import Tarn.Tx.Dispatch

open Tarn hiding dispatch
open Tarn.Tx Tarn.Surface

@[external "setCell(uint256,uint256)(uint256[])"]
def setCell (i x : U256) : Tx (List Nat) := tarn_do
  let mut a : Array U256 := Array.replicate 4 0
  a ← Checked.set a i.val x
  returnBytes (encoded [.ofWords (a.toList.map (·.val))])

@[external "mix(uint256)(uint256)"]
def mix (x : U256) : Tx U256 := do
  let mut a := x
  for i in [0:3] do
    a := Word256.ofNat (wadd (wmul a.val 2) i)
  return a

tx_dispatch dispatch [setCell, mix]
