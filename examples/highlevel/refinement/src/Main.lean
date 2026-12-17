import Adder.Swar
open Adder.Surface Adder.Swar
set_option adder.coreOnly true

open Adder.Prelude in
def binary : View (List Nat) := adder_do
  let cd ← View.context
  let mut out := Array.replicate 4 0
  unchecked do
    for i in [0:4] do
      out[i] := xorLanes4 (argWord cd i) (argWord cd (4 + i))
    return returnWords! 4 out
