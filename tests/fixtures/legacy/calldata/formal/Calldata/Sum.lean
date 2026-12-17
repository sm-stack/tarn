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
import Adder.Prelude

open Adder
open scoped Adder.Prelude

namespace Calldata

/-- The words from the one at `first` on, `n` of them, added up within 2^256. -/
def sumFrom (cd : Call) (first n : Nat) : Nat :=
  (iterate n (0, first) fun _ ((acc, at_) : Nat × Nat) =>
    let x := cd at_
    (acc + x, at_ + 32)).1

def sum (cd : Call) (off : Nat) : Nat :=
  let start := off + Cursor.afterSelector
  sumFrom cd (start + 32) (cd start)

def sumChecked (cd : Call) (off : Nat) : May (List Nat) := kernel_do
  let size := dataSize cd
  require! !(callValue cd) && size >= 36 && off < 2 ^ 64
  let start := off + Cursor.afterSelector
  require! start + 31 < size
  let n := cd start
  require! n < 2 ^ 64
  let first := start + 32
  require! first + n * 32 <= size
  return [sumFrom cd first n]

plain_kernel sum unrolled 4
plain_kernel sumChecked unrolled 4

end Calldata
