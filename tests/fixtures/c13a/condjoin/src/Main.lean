import Adder.Prelude
open Adder.Surface Adder.Surface.View
open scoped Adder.Surface.WordOps

def condjoin : View (List Nat) := do
  let flag ← loadWord 0
  let seed ← loadWord 32
  let mut xs := Array.replicate 4 0
  if flag == 1 then
    xs := xs.set! 0 seed
  let mut acc := 1
  for i in [0:4] do
    acc := acc * 3 + xs[i]!
    acc := acc + i
  return [acc]
