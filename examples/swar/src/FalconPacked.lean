import Tarn.Prelude
import Tarn.Swar
open Tarn.Surface Tarn.Surface.View Tarn.Swar


open Tarn.Prelude in
def FalconPacked.compute : View (List Nat) := tarn_do
  let s ← View.loadWord 0
  let mut buf := Array.replicate 32 (0 : Nat)
  unchecked do
    for i in [0:32] do
      let a ← View.loadWord (32 + 32 * i)
      let b ← View.loadWord (1056 + 32 * i)
      buf[i] := (addMod8 Falcon (mulScalarMod8 Falcon s a) b)
    return returnWords! 32 buf
