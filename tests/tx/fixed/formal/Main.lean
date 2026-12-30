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

@[external "replace(uint256,uint256)(uint256,uint256)"]
def replaceCells (x y : U256) : Tx (List Nat) := tarn_do
  let mut a : Array U256 := Array.replicate 2 0
  a ← Checked.set a 0 x
  a ← Checked.set a 1 y
  let v ← Checked.get a 0
  let w ← Checked.get a 1
  return [w.val,v.val]

-- Exercise both multiplication orders and both directions. The reverse
-- traversal ends at offset four and reads the eight words after x.
@[external "sum(uint256)(uint256)"]
def sumWords (x : U256) : Tx U256 := do
  let mut a := x
  for i in [0:8] do
    let b ← argument (wadd 4 (wmul i 32))
    a := Word256.ofNat (wadd a.val b.val)
  return a

@[external "backwards(uint256)(uint256)"]
def backwards (x : U256) : Tx U256 := do
  let mut a := x
  for i in [0:8] do
    let b ← argument (wadd 260 (wmul (W - 32) i))
    a := Word256.ofNat (wadd a.val b.val)
  return a

tx_dispatch dispatch [setCell, mix, replaceCells, sumWords, backwards]
