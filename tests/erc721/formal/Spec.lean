/- Who may move a token and where it is afterwards, for the source of
   Verified.bytecode. No assumption on Keccak or storage. That the balances
   count the tokens is not claimed. -/
import Statements
import Tarn.Tx.Rules
import Tarn.Tx.Frame

namespace NftSpec
open Tarn hiding dispatch
open Tarn.Tx

/-- The address in the low 160 bits of a mapping's word. -/
def entry (cd : TxCall) (s : Own) (key base : Nat) : Nat := s.slot (hashPair cd key base) % W % 2^160

/-- The source joins its two conditions as words. -/
private theorem either {a b c : Nat} : 0 < wor (weq a b) (weq a c) ↔ a = b ∨ a = c := by
  unfold weq
  split <;> split <;> simp_all <;> decide

/-- A transfer that returned moved a token its `src` owned, by the owner or
    the account approved for it. The token is `dst`'s afterwards. -/
theorem transfer_result {src dst : Address} {id : U256} {cd : TxCall} {s t : Own} {out : List Nat}
    (h : transferFrom src dst id cd s = .pure out t) :
    entry cd s id.val 0 = src.val ∧ 0 < src.val ∧ 0 < dst.val ∧
    (cd.sender = src.val ∨ cd.sender = entry cd s id.val 2) ∧ entry cd t id.val 0 = dst.val := by
  refine returnedWords out t h ?_
  simp +contextual only [transferFrom, Nft.owners.get, Nft.owners.set, Nft.balances.get, Nft.balances.set,
    Nft.approvals.get, Nft.approvals.set, Transfer.emit, entry, either, tx_wp, tx_frame]
  exact fun some own _ _ _ _ _ => own ▸ some

/-- info: 'NftSpec.transfer_result' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms transfer_result

end NftSpec
