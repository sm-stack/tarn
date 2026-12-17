import Adder.Prelude
import Adder.Swar
open Adder.Surface Adder.Swar

open Adder.Prelude in
def binary : View (List Nat) := View.withCall <| adder_do
  let mut out := Array.replicate 4 0
  unchecked do
    for i in [0:4] do
      -- Keep both word projections visible to the library refinement rule.
      let x := Adder.currentCall (4 + 32 * i)
      let y := Adder.currentCall (4 + 32 * (4 + i))
      out[i] := xorLanes4 x y
    return returnWords! 4 out
