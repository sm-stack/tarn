import Adder.Swar
open Adder.Surface Adder.Surface.View Adder.Swar

def compute : View (List Nat) := do
  let cd ← context
  let s := cd 0
  let mut buf := Array.replicate 32 (0 : Nat)
  for j in [0:256] do
    let i := j / 8
    let shift := (j % 8) * 32
    let a := (cd (32 + 32 * i) >>> shift) &&& 0xffffffff
    let b := (cd (1056 + 32 * i) >>> shift) &&& 0xffffffff
    let y := (a * s + b) % Falcon
    buf := buf.set! i (buf[i]! ||| (y <<< shift))
  return (open Adder.Prelude in returnWords! 32 buf)
