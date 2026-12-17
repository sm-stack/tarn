import Adder.Prelude
import Adder.Swar
open Adder.Surface Adder.Surface.View Adder.Swar


open Adder.Prelude in
def FalconPacked.compute : View (List Nat) := adder_do
  let cd ← context
  let s := cd 0
  let mut buf := Array.replicate 32 (0 : Nat)
  unchecked do
    for i in [0:32] do
      let a := cd (32 + 32 * i)
      let b := cd (1056 + 32 * i)
      buf[i] := (addMod8 Falcon (mulScalarMod8 Falcon s a) b)
    return returnWords! 32 buf
