/- What a batch that returned must have done, for the source of
   Verified.bytecode. No assumption on Keccak, storage or the arrays. That a
   batch that failed left nothing is in the model: a revert has no state. -/
import Statements
import Tarn.Tx.Inverse
import Tarn.Tx.Rules
import Tarn.Tx.Frame

namespace BatchSpec
open Tarn hiding dispatch
open Tarn.Tx

/-- The first `n` words at `off`, added without a modulus. -/
def sum (cd : TxCall) (off : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => sum cd off n + cd.toCall (wadd off (wmul 32 n))

/-- A batch that returned had two arrays of one length. It returned the sum
    of the amounts, which did not wrap, and took it from the caller last. -/
theorem batch_result {to : CallArray Address} {amounts : CallArray U256} {cd : TxCall} {s t : Own}
    {total : U256} (h : batchTransfer to amounts cd s = .pure total t) :
    to.len = amounts.len ∧ total.val = sum cd amounts.off to.len ∧
    ∃ u : Own, let slot := hashPair cd (Address.ofWord cd.sender).val 1
      total.val ≤ u.slot slot % W ∧ t = u.sstore slot (u.slot slot % W - total.val) := by
  refine returnedWord total t h ?_
  simp +contextual only [batchTransfer, tx_wp]
  intro len
  refine Run.wp_forIn (fun i a _ => a.val = sum cd amounts.off i) (fun a _ => a.val = sum cd amounts.off amounts.len)
    rfl ?_ (fun _ _ h => len ▸ h) ?_
  · intro i a s next _ all again _
    simp only [Ledger.balances.get, Ledger.balances.set, Transfer.emit, tx_wp]
    exact fun _ _ _ _ _ _ _ => again _ _ (congrArg (· + _) all)
  · intro a u all
    simp +contextual only [Ledger.balances.get, Ledger.balances.set, tx_wp, tx_frame]
    exact fun le _ _ => ⟨all,u,le,rfl⟩

/-- info: 'BatchSpec.batch_result' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms batch_result

end BatchSpec
