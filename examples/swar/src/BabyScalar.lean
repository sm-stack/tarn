import Adder.Swar
open Adder.Surface Adder.Surface.WordOps Adder.Swar

def compute (cd : Call) : May (List Nat) := do
  let s := cd 0
  let mut buf := Array.replicate 64 (0 : Nat)
  for j in [0:256] do
    let i := j / 4
    let shift := (j % 4) * 64
    let a := (cd (32 + 32 * i) >>> shift) &&& 0xffffffffffffffff
    let b := (cd (2080 + 32 * i) >>> shift) &&& 0xffffffffffffffff
    let y := (a * s + b) % BabyBear
    buf := buf.set! i (buf[i]! ||| (y <<< shift))
  return (open Adder.Prelude in returnWords! 64 buf)
