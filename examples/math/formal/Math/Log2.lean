/-
`log2(x)`: the position of the highest set bit of `x`, and 0 for 0. A binary
search without a branch: each step looks at the bits of `x` above those
already counted, which is a shift by a word, not by a constant.
-/
import Adder.Build

open Adder

namespace Math

/-- Add `2^k` to the count `r` where `x`, shifted right by `r`, still has a
    bit at position `2^k` or above. -/
def searchStep (x r : Word) (k : Nat) : K Word := do
  either r (← shl k (← below (← num (2 ^ 2 ^ k - 1)) (← shrBy r x)))

/-- The argument of a Solidity call `log2(uint256)`. -/
def log2 : K (List V) := do
  let x ← argWord 0
  let r ← shl 7 (← below (← num (2 ^ 128 - 1)) x)
  let r ← searchStep x r 6
  let r ← searchStep x r 5
  let r ← searchStep x r 4
  let r ← searchStep x r 3
  let r ← searchStep x r 2
  let r ← searchStep x r 1
  let r ← either r (← below (← num 1) (← shrBy r x))
  return [r.asOutput]

end Math
