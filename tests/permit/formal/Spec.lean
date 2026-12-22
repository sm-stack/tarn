/- What a permit that returned must have checked and written, for the source
   of Verified.bytecode. What precompile 1 answers is a parameter of the
   model: that it names the key which signed is not claimed, nor that
   Keccak-256 has no collisions. -/
import Statements
import Tarn.Tx.Inverse

namespace PermitSpec
open Tarn hiding dispatch
open Tarn.Tx Tarn.Tx.Inverse

private def hashed (text : String) := ABI.keccak256 (text.toUTF8.data.toList.map UInt8.toNat)

-- Evaluated by the compiler of Lean, not by the kernel.
#guard hashed "EIP712Domain(string name,string version,uint256 chainId,address verifyingContract)" = domainType
#guard hashed "Tarn Permit" = nameHash
#guard hashed "1" = versionHash
#guard hashed "Permit(address owner,address spender,uint256 value,uint256 nonce,uint256 deadline)" = permitType

private def words (xs : List Nat) : List (Nat × Nat × Nat) := xs.map fun x => (x,0,32)

def domain (cd : TxCall) : Nat :=
  keccakOf cd.toCall (words [domainType,nameHash,versionHash,cd.blockCtx.chainid % W,cd.self % 2^160])

/-- What the owner signs, by EIP-712 and EIP-2612. -/
def digest (cd : TxCall) (owner spender value nonce deadline : Nat) : Nat :=
  keccakOf cd.toCall [(0x1901,30,2),(domain cd,0,32),
    (keccakOf cd.toCall (words [permitType,owner,spender,value,nonce,deadline]),0,32)]

def nonceSlot (cd : TxCall) (owner : Nat) := hashPair cd owner 3
def allowanceSlot (cd : TxCall) (owner spender : Nat) := hashPair cd spender (hashPair cd owner 2)

private theorem packed {ps : List (Nat × Nat × Nat)} {cd : TxCall} {s t : Own} {x : Nat}
    (h : (Core.hashPacked ps : Tx Nat) cd s = .pure x t) : x = keccakOf cd.toCall ps ∧ s = t := by
  unfold Core.hashPacked at h
  cases h
  exact ⟨rfl,rfl⟩

private theorem recovered {h v r s x : Nat} {cd : TxCall} {a b : Own}
    (e : Tx.recover h v r s cd a = .pure x b) :
    precompileWord cd.toCall .ecRecover ([h,v,r,s].flatMap wordBytes) = some x ∧ a = b := by
  unfold Tx.recover at e
  split at e
  · cases e
  · injection e with e f
    subst e f
    exact ⟨by assumption,rfl⟩

/-- A permit that returned came in time, with the low `s` and the answer of
    ecrecover for the digest above, taken at the owner's nonce, being the
    owner. It raised the nonce, then set the allowance, and wrote no more. -/
theorem permit_result {owner spender : Address} {value deadline v : U256} {r s : Bytes32}
    {cd : TxCall} {a b : Own} {out : List Nat}
    (h : permit owner spender value deadline v r s cd a = .pure out b) :
    let nonce := a.slot (nonceSlot cd owner.val) % W
    cd.blockCtx.timestamp % W ≤ deadline.val ∧ s.val ≤ halfOrder ∧ 0 < owner.val ∧ nonce + 1 < W ∧
    precompileWord cd.toCall .ecRecover ([digest cd owner.val spender.val value.val nonce deadline.val,
      v.val,r.val,s.val].flatMap wordBytes) = some owner.val ∧
    b = ((a.sstore (nonceSlot cd owner.val) (nonce+1)).sstore (allowanceSlot cd owner.val spender.val) value.val).emit
      ⟨[Approval.topic,owner.val,spender.val],bytesOf 32 value.val⟩ := by
  unfold permit domainHash at h
  obtain ⟨_,_,r,h⟩ := ran h
  cases r
  obtain ⟨_,_,r,h⟩ := ran h
  obtain ⟨time,rfl⟩ := required r
  obtain ⟨_,_,r,h⟩ := ran h
  obtain ⟨low,rfl⟩ := required r
  obtain ⟨_,_,r,h⟩ := ran h
  cases r
  obtain ⟨_,_,r,h⟩ := ran h
  obtain ⟨rfl,rfl⟩ := packed r
  obtain ⟨_,_,r,h⟩ := ran h
  obtain ⟨_,_,q,r⟩ := ran r
  cases q
  obtain ⟨_,_,q,r⟩ := ran r
  cases q
  obtain ⟨rfl,rfl⟩ := packed r
  obtain ⟨_,_,r,h⟩ := ran h
  obtain ⟨rfl,rfl⟩ := packed r
  obtain ⟨signer,_,r,h⟩ := ran h
  obtain ⟨answer,rfl⟩ := recovered r
  obtain ⟨_,_,r,h⟩ := ran h
  obtain ⟨some_,rfl⟩ := required r
  obtain ⟨_,_,r,h⟩ := ran h
  obtain ⟨same,rfl⟩ := required r
  obtain ⟨next,_,r,h⟩ := ran h
  obtain ⟨sum,rfl⟩ := added r
  obtain ⟨_,_,r1,h⟩ := ran h
  obtain ⟨_,_,r2,h⟩ := ran h
  obtain ⟨_,_,r3,h⟩ := ran h
  cases h
  have e1 := stored r1
  have e2 := stored r2
  have e3 := emitted r3
  have same := of_decide_eq_true same
  rw [same] at answer some_
  refine ⟨of_decide_eq_true time,of_decide_eq_true low,of_decide_eq_true some_,sum ▸ next.bound,answer,?_⟩
  rw [e3,e2,e1,sum]
  rfl

/-- info: 'PermitSpec.permit_result' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms permit_result

end PermitSpec
