import Adder.Prelude
open scoped Adder.Surface.Unchecked
open Adder.Surface

set_option adder.unroll 4
def sum [CallCtx] (xs : CallArray U256) : U256 :=
  xs.foldl 0 (· + ·)

@[external]
def Balances.sum [CallCtx] (xs : CallArray U256) : View U256 := do
  return _root_.sum xs
