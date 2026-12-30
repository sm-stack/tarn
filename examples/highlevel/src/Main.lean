import Tarn
open Tarn.Surface

open scoped Tarn.Surface.Unchecked in
def sum [CallCtx] (xs : CallArray U256) : U256 :=
  xs.foldl 0 (· + ·)

def Balances.sum (xs : CallArray U256) : Pure U256 := tarn_do
  let mut acc : U256 := 0
  let mut pos := xs.off
  unchecked do
    for _ in [0:xs.len] do
      let x ← Pure.wordAt pos
      acc := acc + x
      pos := Tarn.wadd pos 32
    return acc

contract TypedSum [Balances.sum]
