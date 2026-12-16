import Adder.Swar
open Adder.Surface Adder.Swar

open Adder.Prelude in
def binary [CallCtx] : May (List Nat) := do
  let cd := Adder.currentCall
  let out := Array.tabulate 4 (fun i => xorLanes4 (argWord cd i) (argWord cd (4 + i)))
  return returnWords! 4 out
