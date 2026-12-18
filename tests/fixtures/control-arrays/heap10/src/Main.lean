import Tarn.Prelude
open Tarn Tarn.Prelude
set_option tarn.returnWords 10
abbrev Payload := Array Word

@[external "squares(uint256)(uint256[])"]
def squares (n : Word) : May Payload := kernel_do
  let n := wand n 15
  let mut out := zeros n
  for i in [0:n] do
    out[i] := i * i
  return out
