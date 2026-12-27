/- A loop with more words than a DUP reaches. A turn may put bytes of any length
   together for a call, and until they are sent no word leaves the stack. The
   order and the checks are of no contract. -/
import Tarn.Tx.Dispatch

open Tarn hiding dispatch
open Tarn.Tx

namespace Crowded

storage! S { weight : Mapping Address U256 }

/-- Each of `n` places of `sigs` names an owner. The owner has either shown the hash
    of `data` and `salt` there, or is asked for it with bytes that lie at an offset
    in `sigs`. Returns what the owners weigh together and who weighs the most. -/
@[external "check(bytes,bytes,uint256,uint256,uint256,bytes32)(uint256,address)"]
def check (data sigs : CallBytes) (n quorum most : U256) (salt : Bytes32) : Tx (List Nat) := do
  let hash ← hashBytes ((← data.bytes) ++ bytesOf 32 salt.val)
  let mut last : Address := 0
  let mut sum : U256 := 0
  let mut top : U256 := 0
  let mut first : Address := 0
  for i in [0:n.val] do
    let at_ := wmul 0x41 i
    let r ← sigs.wordAt at_
    let s ← sigs.wordAt (wadd at_ 0x20)
    let v ← sigs.wordAt (wadd at_ 0x21)
    let owner := Address.ofWord r.val
    if wand v.val 0xff = 0 then
      Core.req (decide (wadd s.val 32 ≤ sigs.len)) []
      let len ← sigs.wordAt s.val
      let part ← sigs.slice (wadd s.val 32) len.val
      let r ← Tx.static owner.val (W - 2) (bytesOf 4 0x20c13b0b ++
        encoded [.word salt.val, .ofBytes (← data.bytes), .ofBytes (← part.bytes)])
      succeed r
      Core.req (decide (32 ≤ (← replySize r.2))) []
      Core.req (decide ((← replyWord r.2 0).val = hash)) []
    else
      Core.req (decide (s.val = hash)) []
    Core.req (owner > last) []
    let weight ← S.weight.get owner
    Core.req (weight ≤ most) []
    sum ← sum + weight
    if weight > top then
      top := weight
      first := owner
    last := owner
  Core.req (sum ≥ quorum) []
  return [sum.val, first.val]

tx_dispatch dispatch [check]

end Crowded
