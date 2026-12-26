/- A list whose loop stops early in one side of an `if`, and pieces that the
   other side logs. The names are of no contract. -/
import Tarn.Tx.Dispatch

open Tarn hiding dispatch
open Tarn.Tx

namespace Marked

/-- A loop that stops early in a side of an `if`, whose list is hashed there
    behind the word that stopped it, and pieces that the other side logs. -/
@[external "marked(address,uint256,bytes)(uint256)"]
def marked (to : Address) (n : U256) (data : CallBytes) : Tx (List Nat) := do
  Core.req (decide (n.val < 2^64)) []
  let mut mark : U256 := n
  if n < 9 then
    let mut x : U256 := 0
    let mut out : List Nat := []
    for i in [0:n.val] do
      if x = 5 then break
      let y ← readSlot (wadd 100 i)
      x := y
      out := out ++ [y.val]
    mark := Word256.ofNat (← hashBytes (wordsBytes [x.val] ++ wordsBytes out))
  else
    logBytes [n.val] (bytesOf 20 to.val ++ (← data.bytes) ++ bytesOf 1 n.val)
  sstore 9 mark.val
  return [mark.val]

tx_dispatch dispatch [marked]

end Marked
