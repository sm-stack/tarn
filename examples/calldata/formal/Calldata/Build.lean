/-
The sum of an array of words, written with `Build`: `sum(uint256[])`, as
Solidity's ABI lays the argument out. The first argument word is where the
array starts, counted from the first argument: there its length, then its
elements. The loop keeps two words, the sum so far and the offset of the
next element, and runs as many turns as the length says.

Nothing is checked: a length past the end of the data adds the zeros the
EVM reads there. `Array/Sum.lean` has the same with Solidity's checks.
-/
import Adder.Build

open Adder

namespace Calldata

def sumBuild : K (List V) := do
  let start ← (← argWord 0) + (← num 4)
  let n ← read start
  let first ← start + (← num 32)
  let out ← loopOf n [] [← num 0, first] fun _ _ ws =>
    match ws with
    | [acc, at_] => do
      let acc' ← acc + (← read at_)
      let next ← at_ + (← num 32)
      return ([], [acc', next])
    | _ => pure ([], ws)
  return (out.2.take 1).map Word.asOutput

end Calldata
