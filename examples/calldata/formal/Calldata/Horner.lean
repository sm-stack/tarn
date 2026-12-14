/-
A polynomial evaluated by Horner's rule, as ordinary functions:
`horner(uint256 x, uint256[] c)` is `c[0] + c[1] x + … + c[n-1] x^(n-1)`
modulo the BN254 scalar field's order. The loop starts at the last
coefficient and walks down: its state is the value so far, which the kernel
keeps as a residue, and the offset of the next coefficient, a word. `x` is
from outside the loop and given to field arithmetic alone, so the kernel
carries its residue.

`horner` checks nothing; `hornerChecked` first requires what Solidity
requires of such a call, as `sumChecked` does (`Calldata/Sum.lean`).
-/
import Adder.Prelude

open Adder
open Adder.Prelude

namespace Calldata

/-- Horner's rule on the `n` words that end at `last`, the last coefficient first. -/
def hornerFrom (cd : Call) (x last n : Nat) : Nat :=
  (iterate n (0, last) fun _ ((acc, at_) : Nat × Nat) => (fadd (fmul acc x) (cd at_), at_ - 32)).1

def horner (cd : Call) (x off : Nat) : Nat :=
  let start := off + Cursor.afterSelector
  let n := cd start
  hornerFrom cd x (start + n * 32) n

-- Keeping the guards in Outcome lets both loops take x as a residue.
def hornerChecked (cd : Call) (x off : Nat) : Outcome :=
  let size := dataSize cd
  ensure (!(callValue cd)) <|
  ensure (size >= 68) <|
  ensure (off < 2 ^ 64) <|
  let start := off + Cursor.afterSelector
  ensure (start + 31 < size) <|
  let n := cd start
  ensure (n < 2 ^ 64) <|
  let last := start + n * 32
  ensure (last + 32 <= size) <|
  .returns [hornerFrom cd x last n]

plain_kernel horner unrolled 4
plain_kernel hornerChecked unrolled 4

end Calldata
