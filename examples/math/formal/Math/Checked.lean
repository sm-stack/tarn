/-
`checked(a, b, c, d)`: `(a * b + c) / d` as Solidity 0.8 computes it without
`unchecked`. The call reverts with `Panic(0x11)` where the product or the sum
does not fit in a word, and with `Panic(0x12)` where `d` is zero; where
several fail, with the first in that order.
-/
import Adder.Build

open Adder

namespace Math

/-- The four arguments of a Solidity call `checked(uint256,uint256,uint256,uint256)`. -/
def checked : K (List V) := do
  let a ← argWord 0
  let b ← argWord 1
  let c ← argWord 2
  let d ← argWord 3
  let sum ← checkedAdd (← checkedMul a b) c
  return [(← checkedDiv sum d).asOutput]

end Math
