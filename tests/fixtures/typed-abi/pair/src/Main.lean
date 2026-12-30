import Tarn
open scoped Tarn.Surface.Unchecked
open Tarn

structure Totals where
  sum : U256
  product : U256

def pair (a b : U256) : May (U256 × U256) := kernel_do
  return (a, b)

def totals (a b : U256) : May Totals := kernel_do
  return ⟨a + b, a * b⟩

contract [pair "pair(uint256,uint256)(uint256,uint256)", totals "totals(uint256,uint256)(uint256,uint256)"]
