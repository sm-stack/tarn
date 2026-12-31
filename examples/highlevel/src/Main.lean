import Tarn
open Tarn.Surface

open scoped Tarn.Surface.Unchecked in
def sum [CallCtx] (xs : CallArray U256) : U256 :=
  xs.foldl 0 (· + ·)

def Balances.sum (xs : CallArray U256) : Tx U256 := do
  let mut acc : U256 := 0
  for i in [0:xs.len] do
    let x ← xs.item i
    acc := Tarn.Word256.ofNat (Tarn.wadd acc.val x.val)
  return acc

contract TypedSum [Balances.sum]
