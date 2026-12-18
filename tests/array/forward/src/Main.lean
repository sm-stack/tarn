import Tarn.Prelude
open Tarn.Surface

@[external] def lane (index : U256) : View U256 := tarn_do
  let mut a := Array.replicate 4 (0 : Nat)
  for i in [0:4] do
    if i == 2 then
      a[i] := Tarn.wadd index.val 40
    else
      a[i] := i
  return Checked.Operand.pack (← a[index.val])
