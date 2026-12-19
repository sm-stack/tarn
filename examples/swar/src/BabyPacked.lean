import Tarn.Prelude
import Tarn.Swar
open Tarn.Surface Tarn.Surface.Pure Tarn.Swar


open Tarn.Prelude in
def BabyPacked.compute : Pure (List Nat) := tarn_do
  let s ← Pure.loadWord 0
  let mut buf := Array.replicate 64 (0 : Nat)
  unchecked do
    for i in [0:64] do
      let a ← Pure.loadWord (32 + 32 * i)
      let b ← Pure.loadWord (2080 + 32 * i)
      buf[i] := (addMod4 BabyBear (mulScalarMod4 BabyBear s a) b)
    return returnWords! 64 buf
