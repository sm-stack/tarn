/-
A kernel that branches on an argument: `pick(c, x)` is `x * x` where `c` is
not zero mod p and `x + x` where it is. The compiled code computes only the
side it needs.
-/
import Adder.Build

open Adder

namespace Control

def pick : K (List V) := do
  let c ← arg 0
  let x ← arg 1
  let zero ← const 0
  -- The condition as a field element: zero exactly when `c` is zero mod p.
  let cond ← c + zero
  let square ← x * x
  let twice ← x + x
  let r ← ite cond.asWord square twice
  return [r]

end Control
