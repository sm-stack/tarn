import Adder.Prelude
set_option adder.coreOnly true
open Adder.Surface

@[external] def lane (index : U256) : View U256 := adder_do
  let mut a := Array.replicate 4 (0 : Nat)
  for i in [0:4] do
    if i == 2 then
      a[i] := Adder.wadd index.val 40
    else
      a[i] := i
  return Checked.Operand.pack a[index.val]
