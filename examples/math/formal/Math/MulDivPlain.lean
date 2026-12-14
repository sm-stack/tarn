/-
`mulDiv` once more, as an ordinary Lean function of three numbers: the same
steps as `MulDiv.lean`, written with `let` and the arithmetic of
`Plain.lean`, and read as a kernel by `plain_kernel`.

It reverts with no data where the quotient does not fit in a word, or `d` is
zero. That the result is otherwise the rounded-down quotient is not proved
here either. Its bytecode is that of `MulDiv.lean`, byte for byte.
-/
import Adder.Prelude

open Adder
open scoped Adder.Prelude

namespace Math

/-- One step of Newton's iteration for the inverse of `d` modulo 2^256. -/
def newton (d inv : Nat) : Nat := inv * (2 - d * inv)

def mulDivPlain (a b d : Nat) : May (List Nat) := do
  -- The product as two words: the low one, and the high one from the
  -- product modulo 2^256 - 1.
  let mm := wmulmod a b (Nat.sub W 1)
  let prod0 := a * b
  let prod1 := mm - prod0 - (mm < prod0)
  -- The quotient fits when the high word is below `d`; then `d` is not zero.
  require! prod1 < d
  -- No high word: one division.
  if !prod1 then return [prod0 / d]
  -- Otherwise make the division exact by taking the remainder off the product.
  let remainder := wmulmod a b d
  let high := prod1 - (prod0 < remainder)
  let low := prod0 - remainder
  -- Take the powers of two out of `d`, and shift the product down by them.
  let twos := (0 - d) &&& d
  let odd := d / twos
  let lowShifted := low / twos
  let carry := (0 - twos) / twos + 1
  let dividend := lowShifted ||| (high * carry)
  -- The inverse of the odd part modulo 2^256: correct to four bits, then
  -- doubled six times.
  let seed := (3 * odd) ^^^ 2
  let inv := newton odd seed
  let inv := newton odd inv
  let inv := newton odd inv
  let inv := newton odd inv
  let inv := newton odd inv
  let inv := newton odd inv
  return [dividend * inv]

plain_kernel mulDivPlain

end Math
