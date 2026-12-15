import Adder.Prelude
open Adder

set_option adder.unroll 4
namespace F5
variable [CallCtx]
@[abi "sum(uint256[])(uint256)"]
def sum (xs : CallArray U256) : U256 :=
  xs.foldl 0 (· + ·)
end F5
