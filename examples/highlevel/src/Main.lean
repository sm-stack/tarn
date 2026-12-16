import Adder.Prelude
open Adder.Surface

set_option adder.unroll 4
@[external]
def sum [CallCtx] (xs : CallArray U256) : U256 :=
  xs.foldl 0 (· + ·)
