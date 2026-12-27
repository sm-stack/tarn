/- Bytes of any length on one side of an `if`, where both sides meet again. A
   guard that is called only where there is one has this shape. What an open
   buffer is made of is in tests/dynamic, and joins of words in tests/join. -/
import Tarn.Tx.Dispatch

open Tarn hiding dispatch
open Tarn.Tx

namespace Sides

/-- One side hashes the bytes, one sends and logs them, and one does nothing.
    In the last two the word that leaves is `x`, which what follows reads too:
    two copies of it are on the stack, and either can be the join's. -/
@[external "tell(address,bytes,uint256)(uint256)"]
def tell (to : Address) (data : CallBytes) (x : U256) : Tx (List Nat) := do
  let mut a := x
  if x < 9 then
    a ← readSlot 2
    sstore 7 (← hashBytes (← data.bytes))
  else
    if to ≠ 0 then
      let r ← Tx.call to.val 0 (← gas) (encoded [.word x.val, .ofBytes (← data.bytes)])
      succeed r
      logBytes [x.val] (← data.bytes)
  sstore 0 a.val
  sstore 1 x.val
  return [a.val]

/-- The hash of 64 bytes, and nothing for another number of them. The side that
    hashes them knows how many they are, and the source bounds them nowhere else. -/
@[external "mark(bytes)()"]
def mark (data : CallBytes) : Tx Unit := do
  if data.len = 64 then sstore 0 (← hashBytes (← data.bytes))

tx_dispatch dispatch [tell, mark]

end Sides
