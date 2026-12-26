/- What a relayer is paid back, and bytes and lists beside a loop or an `if`.
   The names and the order are of no contract. `refund` has the sums of the
   payment in Safe's `execTransaction`. -/
import Tarn.Tx.Dispatch

open Tarn hiding dispatch
open Tarn.Tx

namespace Refund

/-- The hash of the same bytes before a loop and in each turn. That they are
    fewer than 2^64 is tested once, before the loop. -/
@[external "stamp(bytes,uint256)()"]
def stamp (data : CallBytes) (n : U256) : Tx (List Nat) := do
  sstore 0 (← hashBytes (← data.bytes))
  for i in [0:n.val] do
    sstore (wadd i 1) (← hashBytes (← data.bytes))
  return []

/-- Pays the gas since the start and `base` at the price of the transaction or
    `most`, whichever is less. Who gets nothing has 2,300 gas of ours. -/
@[external "refund(address,uint256,uint256)(uint256)"]
def refund (to : Address) (base most : U256) : Tx (List Nat) := do
  let start ← gas
  sstore 0 base.val
  let price ← Tx.gasprice
  let price : U256 := if most.val < price then most else Word256.ofNat price
  let used ← (Word256.ofNat start : U256) - (Word256.ofNat (← gas) : U256)
  let payment ← (← used + base) * price
  let r ← Tx.call to.val payment.val (if payment = 0 then 2300 else 0) []
  Core.req r.1 []
  return [payment.val]

/-- The last byte of a word, or what is left of the gas, less `y`. -/
@[external "left(uint256,uint256)(uint256)"]
def left (x y : U256) : Tx (List Nat) := do
  let a ← if x = 0 then (do let g ← gas; pure (Word256.ofNat (wsub g 2500) : U256)) else pure (Word256.ofNat (wand x.val 0xff))
  sstore 0 y.val
  return [(← a - y).val]

/-- A list that a loop writes, on one side hashed and on the other logged and
    sent. What follows is the same for both. -/
@[external "close(address,uint256[],uint256)(uint256)"]
def close (to : Address) (xs : CallArray U256) (x : U256) : Tx (List Nat) := do
  Core.req (decide (xs.len < 2^64)) []
  let mut a := x
  if x < 9 then
    let mut out : List Nat := []
    for i in [0:xs.len] do
      let y ← xs.item i
      out := out ++ [y.val]
    let more ← readSlot 5
    Core.req (decide (more.val < 100)) []
    a := Word256.ofNat (← hashBytes (wordsBytes [more.val] ++ wordsBytes out))
  else if to ≠ 0 then
    let mut out : List Nat := []
    for i in [0:xs.len] do
      let y ← xs.item i
      out := out ++ [y.val]
    logBytes [x.val] (encoded [.word 7, .ofWords out])
    let mut again : List Nat := []
    for i in [0:xs.len] do
      let y ← xs.item i
      let z ← readSlot y.val
      again := again ++ [z.val]
    let r ← Tx.call to.val 0 (← gas) (encoded [.word x.val, .ofWords again])
    succeed r
  sstore 0 a.val
  sstore 1 x.val
  return [a.val]

tx_dispatch dispatch [stamp, refund, left, close]

end Refund
