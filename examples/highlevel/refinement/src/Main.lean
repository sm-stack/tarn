import Adder.Swar
open Adder.Surface Adder.Swar

open Adder.Prelude in
def binary : View (List Nat) := do
  let cd ← View.context
  let out := Array.tabulate 4 (fun i => xorLanes4 (argWord cd i) (argWord cd (4 + i)))
  return returnWords! 4 out
