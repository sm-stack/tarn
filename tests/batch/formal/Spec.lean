/- What a batch that returned must have done, for the source of
   Verified.bytecode. No assumption on Keccak, storage or the arrays. That a
   batch that failed left nothing is in the model: a revert has no state. -/
import Statements
import Tarn.Tx.Inverse
import Tarn.Tx.Turns

namespace BatchSpec
open Tarn hiding dispatch
open Tarn.Tx Tarn.Tx.Inverse

/-- The first `n` words at `off`, added without a modulus. -/
def sum (cd : TxCall) (off : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => sum cd off n + cd.toCall (wadd off (wmul 32 n))

/-- One turn adds its amount to the total. -/
private theorem turn_adds {sender i : Nat} {to : CallArray Address} {amounts : CallArray U256}
    {total : U256} {cd : TxCall} {s t : Own} {r : ForInStep U256}
    (h : (do
      let dst ← to.item i
      let amount ← amounts.item i
      let total ← total + amount
      let old ← Ledger.balances.get dst
      let credit ← old + amount
      Ledger.balances.set dst credit
      Transfer.emit (Address.ofWord sender) dst amount
      pure (.yield total) : Tx (ForInStep U256)) cd s = .pure r t) :
    ∃ next : U256, r = .yield next ∧
      next.val = total.val + cd.toCall (wadd amounts.off (wmul 32 i)) := by
  obtain ⟨_,_,_,h⟩ := ran h
  obtain ⟨amount,_,r1,h⟩ := ran h
  obtain ⟨next,_,r2,h⟩ := ran h
  obtain ⟨_,_,_,h⟩ := ran h
  obtain ⟨_,_,_,h⟩ := ran h
  obtain ⟨_,_,_,h⟩ := ran h
  obtain ⟨_,_,_,h⟩ := ran h
  cases h
  obtain ⟨_,_,_,r1⟩ := ran r1
  cases r1
  exact ⟨next,rfl,(added r2).1⟩

/-- A batch that returned had two arrays of one length. It returned the sum
    of the amounts, which did not wrap, and took it from the caller last. -/
theorem batch_result {to : CallArray Address} {amounts : CallArray U256} {cd : TxCall} {s t : Own}
    {total : U256} (h : batchTransfer to amounts cd s = .pure total t) :
    to.len = amounts.len ∧ total.val = sum cd amounts.off to.len ∧
    ∃ u : Own, let slot := hashPair cd (Address.ofWord cd.sender).val 1
      total.val ≤ u.slot slot % W ∧ t = u.sstore slot (u.slot slot % W - total.val) := by
  unfold batchTransfer at h
  obtain ⟨_,_,r,h⟩ := ran h
  obtain ⟨len,rfl⟩ := required r
  obtain ⟨_,_,r,h⟩ := ran h
  cases r
  obtain ⟨total',_,r,h⟩ := ran h
  have all := looped (fun i (a : U256) => a.val = sum cd amounts.off i) rfl
    (fun i a u r v _ p step => by
      obtain ⟨b,e,q⟩ := turn_adds step
      exact ⟨b,e,q.trans (by rw [p]; rfl)⟩) r
  obtain ⟨held,u,r,h⟩ := ran h
  cases r
  obtain ⟨debit,_,r,h⟩ := ran h
  obtain ⟨le,sub,rfl⟩ := subtracted r
  obtain ⟨_,_,r,h⟩ := ran h
  cases h
  have post := stored r
  rw [sub] at post
  exact ⟨of_decide_eq_true len,all,_,le,post⟩

/-- info: 'BatchSpec.batch_result' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms batch_result

end BatchSpec
