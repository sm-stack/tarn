import Adder.Swar
open Adder.Surface Adder.Surface.View Adder.Swar

set_option adder.coreOnly true

open Adder.Prelude in
def compute : View (List Nat) := adder_do
  let cd ← context
  let s := cd 0
  let mut buf := Array.replicate 32 (0 : Nat)
  unchecked do
    for j in [0:256] do
      let i := j / 8
      let shift := (j % 8) * 32
      let a := (cd (32 + 32 * i) >>> shift) &&& 0xffffffff
      let b := (cd (1056 + 32 * i) >>> shift) &&& 0xffffffff
      let y := (a * s + b) % Falcon
      buf[i] := (buf[i] ||| (y <<< shift))
    return returnWords! 32 buf
