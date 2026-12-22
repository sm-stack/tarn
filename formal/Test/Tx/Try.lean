/- `tryCall` and `tryCreate` as the reader takes them: both ways on with
   effects of their own, and a reply that is read on each. What another call
   replaced is refused. The bytes of such a call are checked in
   tests/payouts. -/
import Tarn.Tx.Dispatch

namespace Try
open Tarn hiding dispatch
open Tarn.Tx

storage! Book { paid : U256, failed : U256 }

def Child.code : List Nat := [0x5f,0x5f,0xf3]

/-- The word that `to` answers, or the size of what it reverted with. -/
@[external "ask(address)(uint256)"]
def ask (to : Address) : Tx (List Nat) := tarn_do
  Tx.tryCall (Tx.call to.val 0 (W - 1) (callData 0x01020304 []))
    (fun data => do
      let n ← Tx.replySize data
      Core.req (32 ≤ n) []
      let w ← Tx.replyWord data 0
      Book.paid.set w
      return [1, w.val])
    fun data => do
      let n ← Tx.replySize data
      let old ← Book.failed.get
      let next ← old + (1 : U256)
      Book.failed.set next
      return [0, n]

/-- The new address, or zero after a second try. -/
@[external "make(uint256)(address)"]
def make (salt : U256) : Tx (List Nat) := tarn_do
  Tx.tryCreate (Tx.create 0 (some salt.val) (embed Child.code [])) (fun a => pure [a]) fun _ => do
    let r ← Tx.create 0 none (embed Child.code [])
    return [r.1]

set_option maxRecDepth 16000

tx_dispatch dispatch [ask, make]

/-- info: 'Try.dispatch.stdCore' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms dispatch.stdCore

def stale (to : Address) : Tx (List Nat) := tarn_do
  Tx.tryCall (Tx.call to.val 0 0 []) (fun _ => pure []) fun data => do
    let _ ← Tx.call to.val 0 0 []
    Tx.relay data

@[external "stale(address)()"]
def stale_ (to : Address) : Tx (List Nat) := stale to
tx_inline stale

/-- error: a reply is read after another call replaced it -/
#guard_msgs (substring := true) in
tx_dispatch readsStale [stale_]

end Try
