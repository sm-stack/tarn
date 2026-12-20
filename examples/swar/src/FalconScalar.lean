import Tarn.Prelude
import Tarn.Swar
open Tarn.Surface Tarn.Surface.Pure Tarn.Swar


open Tarn.Prelude in
def FalconScalar.compute : Pure (List Nat) := tarn_do
  let s ← Pure.loadWord 0
  let mut buf := Array.replicate 32 (0 : Nat)
  unchecked do
    for j in [0:256] do
      let i := j / 8
      let shift := (j % 8) * 32
      let a := ((← Pure.loadWord (32 + 32 * i)) >>> shift) &&& 0xffffffff
      let b := ((← Pure.loadWord (1056 + 32 * i)) >>> shift) &&& 0xffffffff
      let y := (a * s + b) % Falcon
      buf[i] := (buf[i] ||| (y <<< shift))
    return returnWords! 32 buf
