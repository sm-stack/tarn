import Adder.Swar
open Adder.Surface Adder.Surface.View Adder.Swar

set_option adder.coreOnly true

open Adder.Prelude in
def compute : View (List Nat) := adder_do
  let cd ← context
  let s := cd 0
  let mut buf := Array.replicate 64 (0 : Nat)
  unchecked do
    for i in [0:64] do
      let a := cd (32 + 32 * i)
      let b := cd (2080 + 32 * i)
      buf[i] := (addMod4 BabyBear (mulScalarMod4 BabyBear s a) b)
    return returnWords! 64 buf
