/- Direct entry points in standard Lean do, without an ABI dispatcher. -/
import Tarn.Tx.Run

namespace Tarn.Tx

set_option backward.do.legacy false

def LOCK := 0

def balanceDelta : Tx (List Nat) := do
  let self ← address
  let target ← Core.callWord 0
  let amt ← Core.callWord 32
  let before ← sload self
  let (ok, data) ← call target 0 (W-1) (bytesOf 32 (self % W) ++ bytesOf 32 (amt % W))
  Core.req ok []
  Core.req (decide (data.length % W = 32)) []
  Core.req (decide (loadWord (fun i => data.getD i 0) 0 = 1)) []
  let after ← sload self
  return [(after + W - before) % W]

def transfer : Tx (List Nat) := do
  let fromAddr ← caller
  let to ← Core.callWord 0
  let amt ← Core.callWord 32
  let src ← mappingKey fromAddr
  let dst ← mappingKey to
  let bal ← sload src
  Core.req (decide (amt ≤ bal)) []
  sstore src (bal - amt)
  -- Read after the debit, including when to = fromAddr.
  let credit ← sload dst
  let sum := (amt + credit) % W
  Core.req (decide (amt ≤ sum)) []
  sstore dst sum
  emit ⟨[1, fromAddr, to], bytesOf 32 (amt % W)⟩
  return [1]

def withdraw : Tx (List Nat) := do
  let held ← tload LOCK
  Core.req (decide (held = 0)) []
  tstore LOCK 1
  let sender ← caller
  let amt ← Core.callWord 0
  let bal ← sload sender
  Core.req (decide (amt ≤ bal)) []
  sstore sender (bal - amt)
  let (ok, _) ← call sender amt (W-1) []
  Core.req ok []
  tstore LOCK 0
  return []

def batch (n : Nat) : Tx (List Nat) := do
  let sender ← caller
  for _ in [0:n] do
    let _ ← call sender 0 (W-1) []
  return []

def batchCall : Tx (List Nat) := do
  let n ← Core.callWord 0
  batch n

end Tarn.Tx
