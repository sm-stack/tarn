import Adder.Swar
open Adder.Prelude Adder.Swar

def compute (cd : Call) : May (List Word) := do
  require! cd 256 == 256
  let a : Slice4 := ⟨cd 0, cd 32, cd 64, cd 96⟩
  let b : Slice4 := ⟨cd 128, cd 160, cd 192, cd 224⟩
  let z := mulF16Bitslice a b
  return [z.c0, z.c1, z.c2, z.c3]
