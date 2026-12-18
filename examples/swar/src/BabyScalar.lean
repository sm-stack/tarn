import Tarn.Prelude
import Tarn.Swar
open Tarn.Surface Tarn.Swar
open scoped Tarn.Surface.View


open Tarn.Prelude in
def BabyScalar.compute : View (List Nat) := View.withCall <| tarn_do
  let s ← View.loadWord 0
  let mut buf := Array.replicate 64 (0 : Nat)
  unchecked do
    for j in [0:256] do
      let i := j / 4
      let shift := (j % 4) * 64
      let a := (loadWord (32 + 32 * i) >>> shift) &&& 0xffffffffffffffff
      let b := (loadWord (2080 + 32 * i) >>> shift) &&& 0xffffffffffffffff
      let y := (a * s + b) % BabyBear
      buf[i] := (buf[i] ||| (y <<< shift))
    return returnWords! 64 buf
