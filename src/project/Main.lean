import Adder.Prelude
open Adder.Prelude
@[abi "add(uint256 a, uint256 b)(uint256 result)"]
def add (a b : Word) : Word := a + b
