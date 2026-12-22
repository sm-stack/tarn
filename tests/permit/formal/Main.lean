/- An allowance given by signature, as EIP-2612 has it, and spent by
   `transferFrom`. The signer is what precompile 1 answers for the digest
   this source computes. That the answer is the key's address is not a
   statement of the model. -/
import Tarn.Tx.Constructor

open Tarn hiding dispatch
open Tarn.Tx

storage! Ledger {
  totalSupply : U256,
  balances : Mapping Address U256,
  allowances : Mapping Address (Mapping Address U256),
  nonces : Mapping Address U256
}

event! Transfer (indexed from : Address) (indexed to : Address) (value : U256)
event! Approval (indexed owner : Address) (indexed spender : Address) (value : U256)

-- Spec.lean checks each of these against the text it is the hash of.
abbrev domainType := 0x8b73c3c69bb8fe3d512ecc4cf759cc79239f7b179b0ffacaa9a75d522b39400f
abbrev nameHash := 0xffd0ec8da0fec7db67c33c0930b42095592fe707c421f4213f0bb923f0e329f6
abbrev versionHash := 0xc89efdaa54c0f20c7adf612882df0950f5a951637e0307cdcb4c672f298b8bc6
abbrev permitType := 0x6e71edae12b1b97f4d1f60370fef10105fa2faae0126114a169c64845d6126c9

/-- Half the order of secp256k1. The other root of a signature is refused. -/
abbrev halfOrder := 0x7fffffffffffffffffffffffffffffff5d576e7357a4501ddfe92f46681b20a0

def domainHash : Tx Nat := tarn_do
  let chain ← Tx.chainid
  let self ← address
  Core.hashPacked [(domainType,0,32), (nameHash,0,32), (versionHash,0,32), (chain,0,32), (self,0,32)]

tx_inline domainHash

@[external]
def totalSupply : View U256 := Ledger.totalSupply.get

@[external]
def balanceOf (who : Address) : View U256 := Ledger.balances.get who

@[external]
def allowance (owner spender : Address) : View U256 := Ledger.allowances.get owner spender

@[external]
def nonces (owner : Address) : View U256 := Ledger.nonces.get owner

@[external "DOMAIN_SEPARATOR()(bytes32)"]
def separator : Tx (List Nat) := tarn_do
  let d ← domainHash
  return [d]

@[external "permit(address,address,uint256,uint256,uint8,bytes32,bytes32)()"]
def permit (owner spender : Address) (value deadline v : U256) (r s : Bytes32) : Tx (List Nat) := tarn_do
  let now ← Tx.timestamp
  Core.req (decide (now ≤ deadline.val)) []
  Core.req (decide (s.val ≤ halfOrder)) []
  let nonce ← Ledger.nonces.get owner
  let body ← Core.hashPacked [(permitType,0,32), (owner.val,0,32), (spender.val,0,32),
    (value.val,0,32), (nonce.val,0,32), (deadline.val,0,32)]
  let domain ← domainHash
  let digest ← Core.hashPacked [(0x1901,30,2), (domain,0,32), (body,0,32)]
  let signer ← Tx.recover digest v.val r.val s.val
  Core.req (decide (0 < signer)) []
  Core.req (decide (signer = owner.val)) []
  let next ← nonce + (1 : U256)
  Ledger.nonces.set owner next
  Ledger.allowances.set owner spender value
  Approval.emit owner spender value
  return []

@[external "transferFrom(address,address,uint256)(bool)"]
def transferFrom (src dst : Address) (amount : U256) : Tx (List Nat) := tarn_do
  let sender ← caller
  let limit ← Ledger.allowances.get src (Address.ofWord sender)
  let remaining ← limit - amount
  Ledger.allowances.set src (Address.ofWord sender) remaining
  let held ← Ledger.balances.get src
  let debit ← held - amount
  Ledger.balances.set src debit
  let old ← Ledger.balances.get dst
  let credit ← old + amount
  Ledger.balances.set dst credit
  Transfer.emit src dst amount
  return [1]

set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

tx_dispatch dispatch [totalSupply, balanceOf, allowance, nonces, separator, permit, transferFrom]

def construct (owner : Address) (amount : U256) : Tx Unit := tarn_do
  Ledger.totalSupply.set amount
  Ledger.balances.set owner amount
  Transfer.emit 0 owner amount

tx_constructor create := construct
