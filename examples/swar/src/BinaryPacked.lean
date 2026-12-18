import Tarn.Prelude
import Tarn.Swar
open Tarn.Surface Tarn.Surface.View Tarn.Swar

open scoped Tarn.Surface.WordOps

def BinaryPacked.compute : View (List Nat) := tarn_do
  require! (← View.loadWord 256) == 256
  let a : Slice4 := ⟨← View.loadWord 0, ← View.loadWord 32, ← View.loadWord 64, ← View.loadWord 96⟩
  let b : Slice4 := ⟨← View.loadWord 128, ← View.loadWord 160, ← View.loadWord 192, ← View.loadWord 224⟩
  let z := mulF16Bitslice a b
  return [z.c0, z.c1, z.c2, z.c3]
