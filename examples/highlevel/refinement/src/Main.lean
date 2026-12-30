import Tarn
import Tarn.Swar
import Tarn
open Tarn.Surface Tarn.Swar

open Tarn.Prelude in
def binary : Pure (List Nat) := Pure.withCall <| tarn_do
  let mut out := Array.replicate 4 0
  unchecked do
    for i in [0:4] do
      -- Keep both word projections visible to the library refinement rule.
      let x := Tarn.currentCall (4 + 32 * i)
      let y := Tarn.currentCall (4 + 32 * (4 + i))
      out[i] := xorLanes4 x y
    return returnWords! 4 out
