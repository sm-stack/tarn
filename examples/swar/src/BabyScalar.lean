import Adder.Prelude
import Adder.Swar
open Adder.Surface Adder.Swar
open scoped Adder.Surface.View


open Adder.Prelude in
def BabyScalar.compute : View (List Nat) := View.withCall <| adder_do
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
