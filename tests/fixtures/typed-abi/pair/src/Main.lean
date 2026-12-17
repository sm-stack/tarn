import Adder.Prelude
open scoped Adder.Surface.Unchecked
open Adder

structure Totals where
  sum : U256
  product : U256

@[external "pair(uint256,uint256)(uint256,uint256)"]
def pair (a b : U256) : May (U256 × U256) := kernel_do
  return (a, b)

@[external "totals(uint256,uint256)(uint256,uint256)"]
def totals (a b : U256) : May Totals := kernel_do
  return ⟨a + b, a * b⟩
