import Adder.Prelude
import Adder.Swar
open Adder.Surface Adder.Surface.View Adder.Swar

open scoped Adder.Surface.WordOps

def BinaryPacked.compute : View (List Nat) := adder_do
  require! (← View.loadWord 256) == 256
  let a : Slice4 := ⟨← View.loadWord 0, ← View.loadWord 32, ← View.loadWord 64, ← View.loadWord 96⟩
  let b : Slice4 := ⟨← View.loadWord 128, ← View.loadWord 160, ← View.loadWord 192, ← View.loadWord 224⟩
  let z := mulF16Bitslice a b
  return [z.c0, z.c1, z.c2, z.c3]
