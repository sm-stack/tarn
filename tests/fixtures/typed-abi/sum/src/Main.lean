import Tarn
open scoped Tarn.Surface.Unchecked
open Tarn

set_option tarn.unroll 4
namespace TypedAbi
variable [CallCtx]
def sum (xs : CallArray U256) : U256 :=
  xs.foldl 0 (· + ·)
end TypedAbi

contract [TypedAbi.sum "sum(uint256[])(uint256)"]
