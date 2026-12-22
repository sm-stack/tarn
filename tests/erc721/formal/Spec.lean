/- Who may move a token and where it is afterwards, for the source of
   Verified.bytecode. No assumption on Keccak or storage. That the balances
   count the tokens is not claimed. -/
import Statements
import Tarn.Tx.Inverse

namespace NftSpec
open Tarn hiding dispatch
open Tarn.Tx Tarn.Tx.Inverse

/-- The address in the low 160 bits of a mapping's word. -/
def entry (cd : TxCall) (s : Own) (key base : Nat) : Nat := s.slot (hashPair cd key base) % W % 2^160

private theorem masked (x : Nat) : (Address.ofWord x).val = x % 2^160 := and_low 160 x

/-- A transfer that returned moved a token its `src` owned, by the owner or
    the account approved for it. The token is `dst`'s afterwards. -/
theorem transfer_result {src dst : Address} {id : U256} {cd : TxCall} {s t : Own} {out : List Nat}
    (h : transferFrom src dst id cd s = .pure out t) :
    entry cd s id.val 0 = src.val ∧ 0 < src.val ∧ 0 < dst.val ∧
    (cd.sender = src.val ∨ cd.sender = entry cd s id.val 2) ∧ entry cd t id.val 0 = dst.val := by
  unfold transferFrom at h
  obtain ⟨_,_,r,h⟩ := ran h
  cases r
  obtain ⟨owner,_,r0,h⟩ := ran h
  obtain ⟨_,_,r,h⟩ := ran h
  obtain ⟨a,rfl⟩ := required r
  obtain ⟨_,_,r,h⟩ := ran h
  obtain ⟨b,rfl⟩ := required r
  obtain ⟨_,_,r,h⟩ := ran h
  obtain ⟨c,rfl⟩ := required r
  obtain ⟨approved,_,r1,h⟩ := ran h
  obtain ⟨_,_,r,h⟩ := ran h
  obtain ⟨d,rfl⟩ := required r
  obtain ⟨_,_,_,h⟩ := ran h
  obtain ⟨_,_,_,h⟩ := ran h
  obtain ⟨_,_,_,h⟩ := ran h
  obtain ⟨_,_,_,h⟩ := ran h
  obtain ⟨_,_,_,h⟩ := ran h
  obtain ⟨_,_,_,h⟩ := ran h
  obtain ⟨_,_,_,h⟩ := ran h
  obtain ⟨_,u,r2,h⟩ := ran h
  obtain ⟨_,_,r3,h⟩ := ran h
  cases h
  have moved := stored r2
  have logged := emitted r3
  have a := of_decide_eq_true a
  have b := of_decide_eq_true b
  cases r0
  cases r1
  have owner : entry cd s id.val 0 = src.val := (masked _).symm.trans b
  refine ⟨owner,b ▸ a,of_decide_eq_true c,?_,?_⟩
  · have d := of_decide_eq_true d
    by_cases e : cd.sender = src.val
    · exact .inl e
    · refine .inr (Decidable.byContradiction fun f => ?_)
      rw [show (_ : Address).val = _ from masked _] at d
      change 0 < wor (weq cd.sender src.val) (weq cd.sender (entry cd s id.val 2)) at d
      rw [weq,weq,ite_eq_right e,ite_eq_right f] at d
      exact absurd d (by decide)
  · subst logged moved
    change (Own.sstore _ (hashPair cd id.val 0) dst.val).slot _ % W % 2^160 = _
    rw [put_slot,Nat.mod_eq_of_lt (Nat.lt_trans dst.bound (by decide)),Nat.mod_eq_of_lt dst.bound]

/-- info: 'NftSpec.transfer_result' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms transfer_result

end NftSpec
