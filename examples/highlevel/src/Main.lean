import Adder.Prelude
open Adder

set_option adder.unroll 4
@[abi "sum(uint256[])(uint256)"]
def sum [CallCtx] (xs : CallArray U256) : U256 :=
  xs.foldl 0 (· + ·)
