import Adder.Swar
open Adder.Surface Adder.Surface.WordOps Adder.Swar

def compute (cd : Call) : May (List Nat) := do
  let s := cd 0
  let mut buf := Array.replicate 64 (0 : Nat)
  for i in [0:64] do
    let a := cd (32 + 32 * i)
    let b := cd (2080 + 32 * i)
    buf := buf.set! i (addMod4 BabyBear (mulScalarMod4 BabyBear s a) b)
  return (open Adder.Prelude in returnWords! 64 buf)
