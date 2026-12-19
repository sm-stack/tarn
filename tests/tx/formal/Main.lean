/- One checked stateful entry, including ABI dispatch. -/
import Tarn.TxProto.Reader
import Tarn.TxProto.Timer

open Tarn hiding dispatch
open Tarn.TxProto

def transfer : Tx (List Nat) := tarn_do
  let size ← Core.callSize
  Core.req (decide (68 ≤ size)) []
  let sender ← caller
  let to ← Core.callWord 4
  Core.req (decide (to ≤ 0xffffffffffffffffffffffffffffffffffffffff)) []
  let amount ← argument 36
  let src ← mappingKey sender
  let bal ← readSlot src
  let debit ← bal - amount
  sstore src debit.val
  let dst ← mappingKey to
  let old ← readSlot dst
  let credit ← old + amount
  sstore dst credit.val
  logWord [0xddf252ad1be2c89b69c2b068fc378daa952ba7f163c4a11628f55a4df523b3ef,
    sender, to] amount
  return [1]

def balanceOf : Tx (List Nat) := tarn_do
  let size ← Core.callSize
  Core.req (decide (36 ≤ size)) []
  let who ← Core.callWord 4
  Core.req (decide (who ≤ 0xffffffffffffffffffffffffffffffffffffffff)) []
  let key ← mappingKey who
  let bal ← sload key
  return [bal]

def dispatch : Tx (List Nat) := tarn_do
  let value ← Core.callValue
  Core.req (decide (value = 0)) []
  let first ← Core.callWord 0
  let sel ← selector first
  if sel = 0xa9059cbb then
    transfer
  else if sel = 0x70a08231 then
    balanceOf
  else
    throw []

-- Exercise all ordered primitives, including a discarded load, repeated
-- stores and all five topic counts, through the same reader and checker.
def effects : Tx (List Nat) := tarn_do
  let a ← caller
  let b ← address
  let _ ← sload a
  let n ← readSlot a
  sstore b n.val
  sstore b n.val
  tstore a n.val
  let t ← tload a
  logWord [] n
  logWord [a] n
  logWord [a, b] n
  logWord [a, b, t] n
  logWord [a, b, t, n.val] n
  return [1]

-- Both paths perform an effect after the allowance decision. The
-- finite path also checks the debit before committing either write.
def spend : Tx (List Nat) := tarn_do
  let limit ← readSlot 0
  let amount ← argument 4
  if limit.val = U256.max.val then
    sstore 1 amount.val
    return [1]
  else
    let remaining ← limit - amount
    sstore 0 remaining.val
    sstore 1 amount.val
    return [1]

set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 99000

#measure_tx transferReader in
plain_kernel transfer

#measure_tx dispatchReader in
plain_kernel dispatch

plain_kernel effects
plain_kernel spend
