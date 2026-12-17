import Adder.Prelude
open Adder.Surface

open scoped Adder.Surface.Unchecked in
def sum [CallCtx] (xs : CallArray U256) : U256 :=
  xs.foldl 0 (· + ·)

@[external]
def Balances.sum (xs : CallArray U256) : View U256 := adder_do
  let mut acc : U256 := 0
  let mut pos := xs.off
  unchecked do
    for _ in [0:xs.len] do
      let x ← View.wordAt pos
      acc := acc + x
      pos := Adder.wadd pos 32
    return acc
