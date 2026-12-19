/- Regression for the two Lean elaborators. The two mutable locals force
   different state types across the same effectful Core.forLoop. -/
import Tarn.TxProto.Normalize
import Tarn.TxProto.Contracts
import Tarn.TxProto.Programs

namespace Tarn.TxProto

set_option backward.do.legacy false

def countReplies (n x y : Nat) : Tx (Nat × Nat) := do
  let mut a := x
  let mut b := y
  for _ in [0:n] do
    let (ok, _) ← call ⟨a % 2^160, 0, []⟩
    a := a + 1
    b := b + if ok then 1 else 0
  return (a, b)

namespace Legacy
set_option backward.do.legacy true

def balanceDelta : Tx (List Nat) := do
  let self ← address
  let target ← Core.callWord 0
  let amt ← Core.callWord 32
  let before ← sload self
  let (ok, data) ← call ⟨target, 0, bytesOf 32 (self % W) ++ bytesOf 32 (amt % W)⟩
  Core.req ok []
  Core.req (decide (data.length = 32)) []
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
  let (ok, _) ← call ⟨sender, amt, []⟩
  Core.req ok []
  tstore LOCK 0
  return []

def batch (n : Nat) : Tx (List Nat) := do
  let sender ← caller
  for _ in [0:n] do
    let _ ← call ⟨sender, 0, []⟩
  return []

def batchCall : Tx (List Nat) := do
  let n ← Core.callWord 0
  batch n

def countReplies (n x y : Nat) : Tx (Nat × Nat) := do
  let mut a := x
  let mut b := y
  for _ in [0:n] do
    let (ok, _) ← call ⟨a % 2^160, 0, []⟩
    a := a + 1
    b := b + if ok then 1 else 0
  return (a, b)

end Legacy

theorem transfer_normalized (tail : Tail) :
    transfer = fun cd pre => transferPlan.den tail
      (Env.start cd pre 0) := by
  tx_normalize transfer with transferPlan []

theorem withdraw_normalized (tail : Tail) :
    withdraw = fun cd pre => withdrawPlan.den tail
      (Env.start cd pre 0) := by
  tx_normalize withdraw with withdrawPlan [withdrawPlanWith, release, LOCK]

theorem balanceDelta_normalized (tail : Tail) :
    balanceDelta = fun cd pre => deltaPlan.den tail
      (Env.start cd pre 0) := by
  tx_normalize balanceDelta with deltaPlan [deltaRequest, deltaEnd, deltaInput]

theorem batchCall_normalized :
    batchCall = fun cd pre => batchPlan.den (loopTail cd.sender)
      (Env.start cd pre (cd.toCall 0)) := by
  tx_normalize batchCall with batchPlan [batch]

section
set_option backward.do.legacy true

theorem Legacy.transfer_normalized (tail : Tail) :
    Legacy.transfer = fun cd pre => transferPlan.den tail
      (Env.start cd pre 0) := by
  tx_normalize Legacy.transfer with transferPlan []

theorem Legacy.withdraw_normalized (tail : Tail) :
    Legacy.withdraw = fun cd pre => withdrawPlan.den tail
      (Env.start cd pre 0) := by
  tx_normalize Legacy.withdraw with withdrawPlan [withdrawPlanWith, release, LOCK]

theorem Legacy.balanceDelta_normalized (tail : Tail) :
    Legacy.balanceDelta = fun cd pre => deltaPlan.den tail
      (Env.start cd pre 0) := by
  tx_normalize Legacy.balanceDelta with deltaPlan [deltaRequest, deltaEnd, deltaInput]

theorem Legacy.batchCall_normalized :
    Legacy.batchCall = fun cd pre => batchPlan.den (loopTail cd.sender)
      (Env.start cd pre (cd.toCall 0)) := by
  tx_normalize Legacy.batchCall with batchPlan [Legacy.batch]

end

theorem transfer_modes : Legacy.transfer = transfer := by rfl

theorem withdraw_modes : Legacy.withdraw = withdraw := by rfl

theorem balanceDelta_modes : Legacy.balanceDelta = balanceDelta := by rfl

theorem batch_modes : Legacy.batchCall = batchCall := by
  simp only [Legacy.batchCall, Legacy.batch, batchCall, batch, forIn, Core.forLoop,
    MonadTarn.turns, Tx.bind_assoc, Tx.pure_bind]

theorem reply_count_modes (n x y : Nat) : Legacy.countReplies n x y = countReplies n x y := by
  simp only [Legacy.countReplies, countReplies, forIn, Core.forLoop, MonadTarn.turns,
    Std.Legacy.Range.size, Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one,
    Tx.bind_assoc, Tx.pure_bind]
  induction n generalizing x y with
  | zero => rfl
  | succ n ih =>
    simp only [turns, Tx.bind_assoc, Tx.pure_bind]
    congr 1
    funext r
    exact ih _ _

end Tarn.TxProto
