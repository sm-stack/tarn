/-
Field arithmetic as an ordinary Lean function with two results:
`both(x, y)` is `(x + y)^2 + 3 (x + y) + 5` and `-(x + y)`, in the field.

The function is written with `Plain.lean`'s arithmetic and read as a kernel
by `plain_kernel`: its arguments are calldata words, read as field elements
where a field operation takes them.
-/
import Adder.Read

open Adder

namespace Algebra

def both (x y : Nat) : List Nat :=
  let s := fadd x y
  [fadd (fadd (fmul s s) (fmul 3 s)) 5, fneg s]

plain_kernel both

end Algebra
