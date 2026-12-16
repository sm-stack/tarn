import Adder.Swar
open Adder.Surface Adder.Surface.View Adder.Swar

def compute : View (List Nat) := do
  let cd ← context
  let s := cd 0
  let mut buf := Array.replicate 32 (0 : Nat)
  for i in [0:32] do
    let a := cd (32 + 32 * i)
    let b := cd (1056 + 32 * i)
    buf := buf.set! i (addMod8 Falcon (mulScalarMod8 Falcon s a) b)
  return (open Adder.Prelude in returnWords! 32 buf)
