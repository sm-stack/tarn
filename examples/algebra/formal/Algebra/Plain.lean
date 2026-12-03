/-
Field arithmetic written the way it reads on paper, with nothing done for the
compiler: `plain(x, y)` is `(x + y)^2 + 3 (x + y) + 5`, where each `x + y` is
written again, the constants are sums and products of smaller ones, and
terms that are zero or one are left in.

The optimizer shares what is equal and folds what is constant, and the
certificate says, node by node, why that is still this kernel.
-/
import Adder.Build

open Adder

namespace Algebra

def plain : K (List V) := do
  let x ← arg 0
  let y ← arg 1
  let zero ← const 0
  let one ← const 1
  let two ← const 2
  let three ← const 3
  -- (x + y) * (x + y)
  let a ← x + y
  let b ← x + y
  let square ← a * b
  -- (1 + 2) * (x + y)
  let k ← one + two
  let c ← x + y
  let triple ← k * c
  -- (2 + 3) * 1, and a term that is zero
  let five ← two + three
  let last ← five * one
  let nothing ← zero * x
  let s ← square + triple
  let t ← s + last
  let u ← t + nothing
  let r ← u + zero
  return [r]

end Algebra
