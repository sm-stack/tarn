import Adder.Prelude
open Adder.Prelude

set_option adder.unroll 4
@[abi "sum(uint256[])(uint256)"]
def sum (cd : Call) (xs : ArraySlice) : Word :=
  xs.foldl cd 0 (fun acc x => acc + x)
