import Adder.Prelude
import Adder.Swar
open Adder.Surface Adder.Surface.View Adder.Swar


open Adder.Prelude in
def BabyScalar.compute : View (List Nat) := adder_do
  let cd ← context
  let s := cd 0
  let mut buf := Array.replicate 64 (0 : Nat)
  unchecked do
    for j in [0:256] do
      let i := j / 4
      let shift := (j % 4) * 64
      let a := (cd (32 + 32 * i) >>> shift) &&& 0xffffffffffffffff
      let b := (cd (2080 + 32 * i) >>> shift) &&& 0xffffffffffffffff
      let y := (a * s + b) % BabyBear
      buf[i] := (buf[i] ||| (y <<< shift))
    return returnWords! 64 buf
