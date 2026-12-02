/-
Seven functions of signed numbers and of words that a constant shift cannot
write, behind one call `ints(a, b)`: the operations `mulDiv` and `words` do
not use. None can revert.
-/
import Adder.Build

open Adder

namespace Math

/-- The two arguments of a Solidity call `ints(int256,int256)`. -/
def ints : K (List V) := do
  let a ← argWord 0
  let b ← argWord 1
  let quotient ← sdiv a b
  let remainder ← smod a b
  let less ← sbelow a b
  -- `a` shifted right by `b` bits, keeping its sign.
  let shifted ← sar b a
  -- The magnitude of `a`: its sign spread over a word, then (a ^ sign) - sign.
  let sign ← sar (← num 255) a
  let magnitude ← (← xor a sign) - sign
  let power ← pow a b
  let left ← shlBy b a
  return [quotient, remainder, less, shifted, magnitude, power, left].map Word.asOutput

end Math
