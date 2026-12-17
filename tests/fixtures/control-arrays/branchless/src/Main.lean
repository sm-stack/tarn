import Adder.Prelude
open Adder Adder.Prelude
def branchless (cd : Call) : May (List Word) := kernel_do
  let mut acc := cd 0
  for i in [0:(cd 64 &&& 255)] do
    acc := if i < cd 32 then acc else 0
  return [acc]
