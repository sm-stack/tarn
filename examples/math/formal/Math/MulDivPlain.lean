/-
`mulDiv` once more, as an ordinary Lean function of three numbers: the same
steps as `MulDiv.lean`, written with `let` and the arithmetic of
`Plain.lean`, and read as a kernel by `plain_kernel`.

It has no requirement, as a function read this way cannot have one yet: where
the high word of the product is not below `d` it returns a word that means
nothing. That the result is otherwise the rounded-down quotient is not
proved here either.
-/
import Adder.Read

open Adder

namespace Math

/-- One step of Newton's iteration for the inverse of `d` modulo 2^256. -/
def newton (d inv : Nat) : Nat := wmul inv (wsub 2 (wmul d inv))

def mulDivUnchecked (a b d : Nat) : Nat :=
  -- The product as two words: the low one, and the high one from the
  -- product modulo 2^256 - 1.
  let mm := wmulmod a b (2 ^ 256 - 1)
  let prod0 := wmul a b
  let prod1 := wsub (wsub mm prod0) (wlt mm prod0)
  -- No high word: one division.
  let short := wdiv prod0 d
  -- Otherwise make the division exact by taking the remainder off the product.
  let remainder := wmulmod a b d
  let high := wsub prod1 (wlt prod0 remainder)
  let low := wsub prod0 remainder
  -- Take the powers of two out of `d`, and shift the product down by them.
  let twos := wand (wsub 0 d) d
  let odd := wdiv d twos
  let lowShifted := wdiv low twos
  let carry := wadd (wdiv (wsub 0 twos) twos) 1
  let dividend := wor lowShifted (wmul high carry)
  -- The inverse of the odd part modulo 2^256: correct to four bits, then
  -- doubled six times.
  let seed := wxor (wmul 3 odd) 2
  let inv := newton odd seed
  let inv := newton odd inv
  let inv := newton odd inv
  let inv := newton odd inv
  let inv := newton odd inv
  let inv := newton odd inv
  let long := wmul dividend inv
  choose (wiszero prod1) short long

plain_kernel mulDivUnchecked

end Math
