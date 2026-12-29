/- The bitwise operators and the shifts of a `U256`: each is one node of the
   graph, with a literal or a word on either side. -/
import Tarn.Tx.Dispatch
import Tarn.Tx.Generate

namespace Test.Tx.Bits
open Tarn hiding dispatch
open Tarn.Tx Tarn.Surface Tarn.Tx.DAG

@[external "both(uint256,uint256)(uint256)"]
def both (x y : U256) : Tx U256 := pure ((x &&& y) ^^^ (x ||| 1))
/-- The count of a shift is a word or a number, and may be 256 or more. -/
@[external "moved(uint256,uint256)(uint256)"]
def moved (x n : U256) : Tx U256 := pure (((x <<< n) >>> 8) ||| (x >>> n))
/-- In a `Query`, as the operand of a test. -/
@[external "even(uint256)(uint256)"]
def even (x : U256) : Query U256 := do
  Core.req (decide ((x &&& 1).val = 0)) []
  return x >>> 1

tx_dispatch boths [both]
tx_dispatch moveds [moved]
tx_dispatch evens [even]

/-- How often the graph has an operation. -/
private def count (e : Entry) (op : Op) : Nat :=
  (e.nodes.filter fun | .op o _ => decide (o = op) | _ => false).length

example : [.and,.or,.xor].map (count boths.read) = [1,2,1] := by decide +kernel
example : [.shl,.shr,.or].map (count moveds.read) = [1,3,2] := by decide +kernel
example : [.and,.shr].map (count evens.read) = [1,2] := by decide +kernel

end Test.Tx.Bits
