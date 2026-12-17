import Adder.Prelude
import Adder.Swar
open Adder.Surface Adder.Surface.View Adder.Swar


open Adder.Prelude in
def FalconScalar.compute : View (List Nat) := adder_do
  let s ← View.loadWord 0
  let mut buf := Array.replicate 32 (0 : Nat)
  unchecked do
    for j in [0:256] do
      let i := j / 8
      let shift := (j % 8) * 32
      let a := ((← View.loadWord (32 + 32 * i)) >>> shift) &&& 0xffffffff
      let b := ((← View.loadWord (1056 + 32 * i)) >>> shift) &&& 0xffffffff
      let y := (a * s + b) % Falcon
      buf[i] := (buf[i] ||| (y <<< shift))
    return returnWords! 32 buf
