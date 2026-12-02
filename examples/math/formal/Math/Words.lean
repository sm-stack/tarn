/-
Seven one-line functions of words that Solidity libraries carry, behind one
call `words(a, b, c)`: between them they use every word operation `mulDiv`
does not. None can revert.
-/
import Adder.Build

open Adder

namespace Math

/-- The three arguments of a Solidity call `words(uint256,uint256,uint256)`. -/
def words : K (List V) := do
  let a ← argWord 0
  let b ← argWord 1
  let c ← argWord 2
  -- The average of `a` and `b`, whose sum may not fit: (a & b) + (a ^ b) / 2.
  let average ← (← both a b) + (← (← xor a b) / (← num 2))
  -- The smaller of the two, without a branch.
  let smaller ← xor b (← (← xor a b) * (← below a b))
  -- `a - b`, or zero where `b` is the larger.
  let floorSub ← (← below b a) * (← a - b)
  -- Remainder and sum modulo `c`, both zero where `c` is zero.
  let remainder ← a % c
  let sumMod ← addmod a b c
  -- Two 128-bit halves in one word: the low half of `a` above that of `b`.
  let packed ← either (← shl 128 a) (← both b (← num (2 ^ 128 - 1)))
  -- The bits of `a` that are not set in `b`.
  let cleared ← both a (← flip b)
  return [average, smaller, floorSub, remainder, sumMod, packed, cleared].map Word.asOutput

end Math
