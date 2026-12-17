import Adder.Prelude
open scoped Adder.Surface.Unchecked
open Adder.Surface
set_option adder.coreOnly true

def sum [CallCtx] (xs : CallArray U256) : U256 :=
  xs.foldl 0 (· + ·)

@[external]
def Balances.sum [CallCtx] (xs : CallArray U256) : View U256 := adder_do
  let mut acc : U256 := 0
  let mut pos := xs.off
  for _ in [0:xs.len] do
    let x : U256 := Adder.Word256.read Adder.currentCall pos
    acc := acc + x
    pos := Adder.wadd pos 32
  return acc
