/-
The sum of an array of words, as ordinary functions: `sum(uint256[])`, with
the argument as Solidity's ABI lays it out. The first argument word is where
the array starts, counted from the first argument: there its length, then
its elements. The loop keeps two words, the sum so far and the offset of
the next element, and runs as many turns as the length says.

`sum` checks nothing: a length past the end of the data adds the zeros the
EVM reads there. `sumChecked` first requires what Solidity requires of such
a call, and reverts as it does, with no data: that no value is sent, that
the data holds the argument word, that the array's start and length are
below 2^64, and that the data holds the length and every element.
-/
import Adder.Read

open Adder

namespace Calldata

/-- The words from the one at `first` on, `n` of them, added up within 2^256. -/
def sumFrom (cd : Call) (first n : Nat) : Nat :=
  (iterate n (0, first) fun _ ((acc, at_) : Nat × Nat) => (wadd acc (cd at_), wadd at_ 32)).1

def sum (cd : Call) (off : Nat) : Nat :=
  let start := wadd off 4
  sumFrom cd (wadd start 32) (cd start)

def sumChecked (cd : Call) (off : Nat) : Outcome :=
  let size := dataSize cd
  .require (wiszero (callValue cd)) [] <|
  .require (wiszero (wlt size 36)) [] <|
  .require (wlt off (2 ^ 64)) [] <|
  let start := wadd off 4
  .require (wlt (wadd start 31) size) [] <|
  let n := cd start
  .require (wlt n (2 ^ 64)) [] <|
  let first := wadd start 32
  .require (wiszero (wlt size (wadd first (wmul n 32)))) [] <|
  .returns [sumFrom cd first n]

plain_kernel sum unrolled 4
plain_kernel sumChecked unrolled 4

end Calldata
