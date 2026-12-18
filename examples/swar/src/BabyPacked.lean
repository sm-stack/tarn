import Tarn.Prelude
import Tarn.Swar
open Tarn.Surface Tarn.Surface.View Tarn.Swar


open Tarn.Prelude in
def BabyPacked.compute : View (List Nat) := tarn_do
  let s ← View.loadWord 0
  let mut buf := Array.replicate 64 (0 : Nat)
  unchecked do
    for i in [0:64] do
      let a ← View.loadWord (32 + 32 * i)
      let b ← View.loadWord (2080 + 32 * i)
      buf[i] := (addMod4 BabyBear (mulScalarMod4 BabyBear s a) b)
    return returnWords! 64 buf
