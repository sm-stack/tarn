/-
Sixteen rounds over two numbers, each with its constant, written out: a
fold over the constants. The optimizer finds the round it repeats and
builds the kernel as a loop of a fixed number of turns too.

Written twice: `sixteen`, an ordinary function, and `sixteenBuild`, with
`Build`. The two are laid out to the same bytes.
-/
import Adder.Surface.Read
import Adder.Proof.Build

open Adder

namespace Straight

/-- Sixteen constants: the byte `i + 1`, thirty-one times. -/
def roundConstants : List Nat :=
  (List.range 16).map fun i => (i + 1) * 0x01010101010101010101010101010101010101010101010101010101010101

/-- A round: `(a, b)` to `(z^5, z^2)`, where `z` is `a + b + c`. -/
def round (s : Nat × Nat) (c : Nat) : Nat × Nat :=
  let (a, b) := s
  let z := fadd (fadd a b) c
  let z2 := fmul z z
  (fmul (fmul z2 z2) z, z2)

/-- The sixteen rounds, from the product of the two arguments and its
    square. -/
def sixteen (x y : Nat) : List Nat :=
  let p := fmul x y
  let (a, b) := roundConstants.foldl round (p, fmul p p)
  [a, b]

plain_kernel sixteen

/-- The same round with `Build`. -/
def roundBuild (s : V × V) (c : Nat) : K (V × V) := do
  let (a, b) := s
  let z ← (← a + b) + (← const c)
  let z2 ← z * z
  return (← (← z2 * z2) * z, z2)

/-- The same sixteen rounds with `Build`. -/
def sixteenBuild : K (List V) := do
  let x ← arg 0
  let y ← arg 1
  let p ← x * y
  let (a, b) ← roundConstants.foldlM roundBuild (p, ← p * p)
  return [a, b]

end Straight
