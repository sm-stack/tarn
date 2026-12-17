import Adder.Prelude
import Adder.Swar
open Adder.Surface Adder.Surface.View Adder.Swar

open scoped Adder.Surface.WordOps

def BinaryPacked.compute : View (List Nat) := adder_do
  let cd ← context
  require! cd 256 == 256
  let a : Slice4 := ⟨cd 0, cd 32, cd 64, cd 96⟩
  let b : Slice4 := ⟨cd 128, cd 160, cd 192, cd 224⟩
  let z := mulF16Bitslice a b
  return [z.c0, z.c1, z.c2, z.c3]
