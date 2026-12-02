/-
`mulDiv(a, b, d)`: `a * b / d` rounded down, with the product taken in full
512 bits, as Uniswap's `FullMath.mulDiv` (after Remco Bloemen) computes it.
It reverts where the quotient does not fit in a word, or `d` is zero.

Nothing here is field arithmetic: every node is a word, and every operation
wraps at 2^256 as the EVM's does. That the result is the rounded-down
quotient is not proved here; the kernel is the algorithm, step for step.
-/
import Adder.Build

open Adder

namespace Math

/-- One step of Newton's iteration for the inverse of `d` modulo 2^256:
    `inv * (2 - d * inv)`, which doubles the number of correct bits. -/
def refine (d inv : Word) : K Word := do
  inv * (← (← num 2) - (← d * inv))

/-- The three arguments of a Solidity call `mulDiv(uint256,uint256,uint256)`. -/
def mulDiv : K (List V) := do
  let a ← argWord 0
  let b ← argWord 1
  let d ← argWord 2
  -- The product as two words: the low one, and the high one from the
  -- product modulo 2^256 - 1.
  let mm ← mulmod a b (← flip (← num 0))
  let prod0 ← a * b
  let prod1 ← (← mm - prod0) - (← below mm prod0)
  -- The quotient fits when the high word is below `d`; then `d` is not zero.
  require (← below prod1 d)
  -- No high word: one division.
  let short ← prod0 / d
  -- Otherwise make the division exact by taking the remainder off the product.
  let remainder ← mulmod a b d
  let high ← prod1 - (← below prod0 remainder)
  let low ← prod0 - remainder
  -- Take the powers of two out of `d`, and shift the product down by them.
  let twos ← both (← (← num 0) - d) d
  let odd ← d / twos
  let lowShifted ← low / twos
  let carry ← (← (← (← num 0) - twos) / twos) + (← num 1)
  let dividend ← either lowShifted (← high * carry)
  -- The inverse of the odd part modulo 2^256: correct to four bits, then
  -- doubled six times.
  let seed ← xor (← (← num 3) * odd) (← num 2)
  let inv ← refine odd seed
  let inv ← refine odd inv
  let inv ← refine odd inv
  let inv ← refine odd inv
  let inv ← refine odd inv
  let inv ← refine odd inv
  let long ← dividend * inv
  return [(← iteWord (← isZero prod1) short long).asOutput]

end Math
