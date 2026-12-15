import Adder.Prelude
open Adder Adder.Prelude

@[abi "scratch(uint256,uint256)(uint256)"]
def scratch (m n : Word) : May Word := do
  let mut acc := 0
  for i in [:m] do
    if n < 64 then
      let tmp := Array.replicate n (0 : Nat)
      let tmp := tmp.set! i (i + 1)
      acc := acc + tmp[i]!
    else throw [7]
  return acc
