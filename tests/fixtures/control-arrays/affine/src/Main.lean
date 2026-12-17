import Adder.Prelude
open Adder Adder.Prelude
def affine (cd : Call) : May (List Word) := kernel_do
  let a := zeros 512
  let mut acc := cd 32
  for g in [0:43] do
    acc := acc * a[7 + 3*(g <<< (cd 0 &&& 2))]!
  return [acc]
