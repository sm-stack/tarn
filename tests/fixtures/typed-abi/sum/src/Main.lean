import Adder.Prelude
open scoped Adder.Surface.Unchecked
open Adder

set_option adder.unroll 4
namespace TypedAbi
variable [CallCtx]
@[external "sum(uint256[])(uint256)"]
def sum (xs : CallArray U256) : U256 :=
  xs.foldl 0 (· + ·)
end TypedAbi
