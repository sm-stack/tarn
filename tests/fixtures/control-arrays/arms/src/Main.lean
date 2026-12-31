import Tarn
open Tarn Tarn.Surface
open scoped Tarn.Surface.WordOps

/- Arrays of one length in the arms of a turn. `a` is of one arm alone, and the
   join after it leaves its region with no name. `d` and `e` are of the two arms
   of the next test. The code reserves for `d` before that test, so the arm of
   `e` has a second region, which the join drops again. -/
def arms (x y : Nat) : Pure Nat := tarn_do
  unchecked do
    let mut acc := y
    for i in [0:20] do
      if (x >>> i) &&& 1 = 0 then
        let mut a := Array.replicate 4 (0 : Nat)
        a[acc &&& 3] := x
        acc := a[i &&& 3] + 3
      else
        acc := acc * 5
      if (y >>> i) &&& 1 = 0 then
        let mut d := Array.replicate 4 (0 : Nat)
        d[acc &&& 3] := x
        acc := d[i &&& 3] + 3
      else
        let mut e := Array.replicate 4 (0 : Nat)
        e[x &&& 3] := acc
        acc := e[acc &&& 3] + 7
    return acc

contract arms [arms "arms(uint256,uint256)(uint256)"]
