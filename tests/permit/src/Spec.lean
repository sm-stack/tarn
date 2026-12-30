/- What a permit that returned must have checked and written, for the source
   of Verified.bytecode. What precompile 1 answers is a parameter of the
   model: that it names the key which signed is not claimed, nor that
   Keccak-256 has no collisions. -/
import Statements
import Tarn.Tx.Rules
import Tarn.Tx.Frame

namespace PermitSpec
open Tarn hiding dispatch
open Tarn.Tx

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
  refine returnedWords out b h ?_
  simp +contextual only [permit, domainHash, Ledger.nonces.get, Ledger.nonces.set, Ledger.allowances.set,
    Approval.emit, digest, domain, nonceSlot, allowanceSlot, words, List.map, tx_wp, tx_frame]
  exact fun _ _ _ _ some same _ _ => same ▸ some

/-- info: 'PermitSpec.permit_result' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms permit_result

end PermitSpec
