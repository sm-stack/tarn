/-
A polynomial evaluated by Horner's rule, as ordinary functions:
`horner(uint256 x, uint256[] c)` is `c[0] + c[1] x + … + c[n-1] x^(n-1)`
modulo the BN254 scalar field's order. The loop starts at the last
coefficient and walks down: its state is the value so far, which the kernel
keeps as a residue, and the offset of the next coefficient, a word. `x` is
from outside the loop and given to field arithmetic alone, so the kernel
carries its residue.

`horner` checks nothing; `hornerChecked` first requires what Solidity
requires of such a call, as `sumChecked` does (`Array/Sum.lean`).
-/
import Adder.Read

open Adder

namespace Calldata

/-- Horner's rule on the `n` words that end at `last`, the last coefficient first. -/
def hornerFrom (cd : Call) (x last n : Nat) : Nat :=
  (iterate n (0, last) fun _ ((acc, at_) : Nat × Nat) => (fadd (fmul acc x) (cd at_), wsub at_ 32)).1

def horner (cd : Call) (x off : Nat) : Nat :=
  let start := wadd off 4
  let n := cd start
  hornerFrom cd x (wadd start (wmul n 32)) n

def hornerChecked (cd : Call) (x off : Nat) : Outcome :=
  let size := dataSize cd
  .require (wiszero (callValue cd)) [] <|
  .require (wiszero (wlt size 68)) [] <|
  .require (wlt off (2 ^ 64)) [] <|
  let start := wadd off 4
  .require (wlt (wadd start 31) size) [] <|
  let n := cd start
  .require (wlt n (2 ^ 64)) [] <|
  let last := wadd start (wmul n 32)
  .require (wiszero (wlt size (wadd last 32))) [] <|
  .returns [hornerFrom cd x last n]

plain_kernel horner unrolled 4
plain_kernel hornerChecked unrolled 4

end Calldata
