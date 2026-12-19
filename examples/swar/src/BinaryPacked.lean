import Tarn.Prelude
import Tarn.Swar
open Tarn.Surface Tarn.Surface.Pure Tarn.Swar

open scoped Tarn.Surface.WordOps

def BinaryPacked.compute : Pure (List Nat) := tarn_do
  require! (← Pure.loadWord 256) == 256
  let a : Slice4 := ⟨← Pure.loadWord 0, ← Pure.loadWord 32, ← Pure.loadWord 64, ← Pure.loadWord 96⟩
  let b : Slice4 := ⟨← Pure.loadWord 128, ← Pure.loadWord 160, ← Pure.loadWord 192, ← Pure.loadWord 224⟩
  let z := mulF16Bitslice a b
  return [z.c0, z.c1, z.c2, z.c3]
