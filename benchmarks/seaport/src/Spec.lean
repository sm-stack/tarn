-- SPDX-License-Identifier: MIT
/- What is proved of this part of Seaport beyond what its code
   computes. Main.lean is the subject. The theorems named `runtime_` are about
   the deployed bytes, for every calldata, state, sender and block, and the
   others are about `dispatch` or a part of it and serve them.

   `runtime_effects`: all that a call which commits can have done to the storage.
   `runtime_guarded`: while an order is being filled, no call changes anything.
   `runtime_spent`: of an order that is cancelled or filled in part or whole
   nothing more is filled, and a cancelled one stays cancelled.
   `runtime_counter`: a different counter stays or aliases a changed status.
   `runtime_increment` and `runtime_increment_guarded`: what `incrementCounter`
   does, to the word, and that it reverts while an order is being filled.

   The first, third and fourth assume `Reentered`: a callee changes the storage
   of Seaport only by calling Seaport, to any depth. The third and fourth
   assume one inequality against the sender's counter slot.

   Not proved here: that whoever fills an order was allowed to, which is the
   check of a signature, what the tokens, the conduits and the zones do, that the
   offerer and the recipients get their amounts, and anything of gas. That who
   cancels an order is its offerer or its zone is part of `runtime_effects`. -/
import Spec.Effects
import Tarn.Tx.Spec.Patterns

set_option maxRecDepth 16000

namespace SeaportSpec
open Tarn hiding dispatch
open Tarn.Tx Seaport
open Tarn.Surface hiding CallBytes

/-- With the transient lock set, even a returning call leaves the state intact. -/
theorem lock_held : HoldsLock REENTRANCY_GUARD_SLOT dispatch :=
  guarded (Locked REENTRANCY_GUARD_SLOT)

/-- A single counter or order update has a one-word storage footprint. -/
theorem single_write {q : Nat} {s t : Own} (lt : q < W) (h : But q s t) :
    ChangesOnly [⟨q,1⟩] s t := ChangesOnly.one lt h

/-! ### The deployed bytes -/

/-- The selector and no value. -/
structure Increments (cd : TxCall) : Prop where
  selected : wshr 224 (cd.toCall 0) = 0x5b34b966
  free : callValue cd.toCall = 0
  size : 4 ≤ dataSize cd.toCall

private theorem increments_called {cd : TxCall} {s : Own} (h : Increments cd) : dispatch cd s = increments cd s :=
  External.route_hit (m := dispatch.methods[2]) dispatch.distinct (List.getElem_mem _) h.selected (.inr h.free) h.size rfl

theorem runtime_effects (cd : TxCall) (s : Own) (words : List Nat) (own : Deployed cd words) :
    ∃ r, Runs cd s (Verified.code ++ words) r ∧
      r.wp (Reentered dispatch) (Leaves fun t => Effect cd s t ∧ Still s t) := by
  tx_runtime effects

theorem runtime_guarded (allowed : Allowed) (cd : TxCall) (s : Own) (words : List Nat) (own : Deployed cd words)
    (on : Guarded s) : ∃ r, Runs cd s (Verified.code ++ words) r ∧ r.wp allowed (Leaves (· = s)) := by
  tx_runtime guarded

/-- Of an order that is cancelled or filled in any part nothing more is filled,
    and a cancelled one stays so. -/
theorem runtime_spent (cd : TxCall) (s : Own) (words : List Nat) (own : Deployed cd words) (order : Nat)
    (spent : ¬ Open (s.slot (statusAt cd order) % W)) (apart : statusAt cd order ≠ counterAt cd cd.sender) :
    ∃ r, Runs cd s (Verified.code ++ words) r ∧ r.wp (Reentered dispatch)
      (Leaves fun t => Settled (s.slot (statusAt cd order) % W) (t.slot (statusAt cd order) % W)) := by
  tx_runtime
  exact (effects cd s).leaves fun _ h => spent_stays h.1 spent apart

/-- A different counter can change only at the slot of a changed order status. -/
theorem runtime_counter (cd : TxCall) (s : Own) (words : List Nat) (own : Deployed cd words) (who : Nat)
    (other : counterAt cd who ≠ counterAt cd cd.sender) :
    ∃ r, Runs cd s (Verified.code ++ words) r ∧ r.wp (Reentered dispatch)
      (Leaves fun t => t.slot (counterAt cd who) % W = s.slot (counterAt cd who) % W ∨
      ∃ order, counterAt cd who = statusAt cd order ∧ t.slot (statusAt cd order) % W ≠ s.slot (statusAt cd order) % W) := by
  tx_runtime
  exact (effects cd s).leaves fun _ h => others_stay h.1 other

/-- `incrementCounter` with the guard open: the word that it returns, the one
    slot that it writes and its log. -/
theorem runtime_increment (cd : TxCall) (s : Own) (words : List Nat) (own : Deployed cd words) (h : Increments cd)
    (live : cd.static = false) (free : s.temp REENTRANCY_GUARD_SLOT % W = 0) :
    Runs cd s (Verified.code ++ words)
      (.pure [raised cd s] ((s.sstore (counterAt cd cd.sender) (raised cd s)).emit (counted cd s))) := by
  rw [← increments_free free live, ← increments_called h]
  exact Verified.bytecode _ own.1 cd s own.2

/-- With the guard set it reverts with `NoReentrantCalls()`. -/
theorem runtime_increment_guarded (cd : TxCall) (s : Own) (words : List Nat) (own : Deployed cd words)
    (h : Increments cd) (on : Guarded s) :
    Runs cd s (Verified.code ++ words) (.reverts [0x7f,0xa8,0xa9,0x87]) := by
  have := Verified.bytecode _ own.1 cd s own.2
  rw [increments_called h, increments_refused (fun e => absurd (e.symm.trans on) (by decide))] at this
  exact this

axioms_within [propext, Quot.sound] for
  lock_held single_write
  runtime_effects runtime_guarded runtime_spent runtime_counter runtime_increment
  runtime_increment_guarded

end SeaportSpec
