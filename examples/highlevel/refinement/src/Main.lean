import Adder.Swar
open Adder.Prelude Adder.Swar

def binary (cd : Call) : May (List Word) := do
  let out := Array.tabulate 4 (fun i => xorLanes4 (argWord cd i) (argWord cd (4 + i)))
  return returnWords! 4 out
