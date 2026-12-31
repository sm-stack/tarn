import Tarn
open scoped Tarn.Surface.Unchecked
open Tarn

namespace TypedAbi
variable [CallCtx]
def sum (xs : CallArray U256) : U256 :=
  xs.foldl 0 (· + ·)
end TypedAbi

open Tarn.Tx

def sumWords (xs : CallArray U256) : Tx U256 := do
  let mut total : U256 := 0
  for i in [0:xs.len] do
    total := Word256.ofNat (wadd total.val (← xs.item i).val)
  return total

contract SumTable [sumWords "sum(uint256[])(uint256)"]
