import Adder.Precompiles
open Adder.Surface

-- An equality of two typed words as a requirement: alone, and beside a
-- flag in the other side of a branch.
@[external] def same (x y : U256) : May U256 := do
  require! x.val = y.val
  return x + y

@[external] def gate (x y : U256) (b : Bool) : May U256 := do
  if x.val < 9 then
    require! b
    return y + y
  else
    require! x.val = y.val
    return 59 * x
