/-
A matrix of sixteen wide constants applied twice to four numbers: each
constant is read twice, and the sixteen do not all fit on the stack beside
the modulus and the values, so the code keeps the less read of them in
memory after the words it returns.
-/
import Adder.Surface.Read

open Adder

namespace Straight

abbrev Four := Nat × Nat × Nat × Nat

/-- The entry in row `i` and column `j`: a number of 31 bytes, and in the
    last row that number and the modulus more. A constant of the source
    need not be below the modulus: the code holds its residue, and the
    upper check takes a literal for a constant it is congruent to. -/
def entry (i j : Nat) : Nat :=
  (4 * i + j + 1) * 0x01030507090b0d0f11131517191b1d1f21232527292b2d2f31333537393b3d + (if i = 3 then P else 0)

/-- A row of the matrix times the four. -/
def row (i : Nat) (s : Four) : Nat :=
  let (a, b, c, d) := s
  fadd (fadd (fmul a (entry i 0)) (fmul b (entry i 1))) (fadd (fmul c (entry i 2)) (fmul d (entry i 3)))

/-- The matrix times the four. -/
def mixOnce (s : Four) : Four := (row 0 s, row 1 s, row 2 s, row 3 s)

/-- The matrix applied twice to the four arguments. -/
def mix (a b c d : Nat) : List Nat :=
  let (w, x, y, z) := mixOnce (mixOnce (a, b, c, d))
  [w, x, y, z]

plain_kernel mix

end Straight
