import Tarn
open Tarn Tarn.Surface
open scoped Tarn.Surface.WordOps

/- Two arrays of one length in one turn. `GenArr` has no proof of the two
   cheapest layouts, and the build takes the third. The bytes are right. -/
def pair (x y : Nat) : Pure Nat := tarn_do
  unchecked do
    let mut last := 0
    let mut acc := y
    for i in [0:3] do
      let mut a := Array.replicate 4 (0 : Nat)
      let mut b := Array.replicate 4 (0 : Nat)
      b[acc &&& 3] := x + i
      a[x &&& 3] := b[i &&& 3] + acc
      acc := a[acc &&& 3] + 3
      last := acc ^^^ b[x &&& 3]
    return last

contract pair [pair "pair(uint256,uint256)(uint256)"]
