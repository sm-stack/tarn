-- SPDX-License-Identifier: MIT
/- ERC20.sol of Solady with EIP-2612 and without what a token overrides: the
   name, the symbol and who may mint. The slots, the errors, the events and the
   order of the checks are those of the original. Permit2 has an infinite
   allowance from everyone, as the original sets it unless a token says
   otherwise. weth has a copy of this file. -/
import Tarn.Tx.Dispatch

open Tarn hiding dispatch
open Tarn.Tx

error! TotalSupplyOverflow
error! InsufficientBalance
error! InsufficientAllowance
error! InvalidPermit
error! PermitExpired
error! Permit2AllowanceIsFixedAtInfinity

event! Transfer (indexed from : Address) (indexed to : Address) (amount : U256)
event! Approval (indexed owner : Address) (indexed spender : Address) (amount : U256)

namespace Token

/-! ### Where the storage lies -/

abbrev SUPPLY : Nat := 0x05345cdf77eb68f44c

/-- The slot of what a seed keeps for an account: the hash of the 20 bytes of
    the account, eight zeros and the four bytes of the seed. -/
def slotOf (seed : Nat) (who : Address) : Query Nat :=
  Core.hashPacked [(who.val, 12, 20), (seed, 20, 12)]

def balanceSlot (who : Address) : Query Nat := slotOf 0x87a211a2 who
def nonceSlot (who : Address) : Query Nat := slotOf 0x38377508 who

/-- The same bytes and then the 20 bytes of the spender. -/
def allowanceSlot (owner spender : Address) : Query Nat :=
  Core.hashPacked [(owner.val, 12, 20), (0x7f5e9f20, 20, 12), (spender.val, 12, 20)]

/-- An allowance that a transfer does not use up. -/
def INFINITE : U256 := U256.max

abbrev PERMIT2 : Nat := 0x000000000022D473030F116dDEE9F6B43aC78BA3

/-! ### What a token is made of. As in the original no sum of balances is
    checked, since none is over the supply. -/

def take (who : Address) (amount : U256) : Tx Unit := tarn_do
  let slot ← balanceSlot who
  let held ← readSlot slot
  Core.req (amount ≤ held) InsufficientBalance
  sstore slot (wsub held.val amount.val)

def give (who : Address) (amount : U256) : Tx Unit := tarn_do
  let slot ← balanceSlot who
  let held ← readSlot slot
  sstore slot (wadd held.val amount.val)

def move (src dst : Address) (amount : U256) : Tx Unit := tarn_do
  take src amount
  give dst amount
  Transfer.emit src dst amount

def mintTo (dst : Address) (amount : U256) : Tx Unit := tarn_do
  let before ← readSlot SUPPLY
  let after := wadd before.val amount.val
  Core.req (before.val ≤ after) TotalSupplyOverflow
  sstore SUPPLY after
  give dst amount
  Transfer.emit 0 dst amount

def burnFrom (src : Address) (amount : U256) : Tx Unit := tarn_do
  take src amount
  let supply ← readSlot SUPPLY
  sstore SUPPLY (wsub supply.val amount.val)
  Transfer.emit src 0 amount

/-- Only an infinite allowance can be set for Permit2. -/
def checkPermit2 (spender : Address) (amount : U256) : Tx Unit :=
  Core.req (spender.val ≠ PERMIT2 ∨ amount = INFINITE) Permit2AllowanceIsFixedAtInfinity

def allow (owner spender : Address) (amount : U256) : Tx Unit := tarn_do
  let slot ← allowanceSlot owner spender
  sstore slot amount.val
  Approval.emit owner spender amount

/-! ### ERC-20 -/

@[external "decimals()(uint8)"]
def decimals : View (List Nat) := tarn_do
  return [18]

@[external "totalSupply()(uint256)"]
def totalSupply : View U256 := View.readSlot SUPPLY

@[external "balanceOf(address)(uint256)"]
def balanceOf (owner : Address) : Query U256 := tarn_do
  let slot ← balanceSlot owner
  View.readSlot slot

@[external "allowance(address,address)(uint256)"]
def allowance (owner spender : Address) : Query U256 := tarn_do
  if spender.val = PERMIT2 then
    return INFINITE
  let slot ← allowanceSlot owner spender
  View.readSlot slot

@[external "approve(address,uint256)(bool)"]
def approve (spender : Address) (amount : U256) : Tx (List Nat) := tarn_do
  let sender ← caller
  checkPermit2 spender amount
  allow (Address.ofWord sender) spender amount
  return [1]

@[external "transfer(address,uint256)(bool)"]
def transfer (to : Address) (amount : U256) : Tx (List Nat) := tarn_do
  let sender ← caller
  move (Address.ofWord sender) to amount
  return [1]

@[external "transferFrom(address,address,uint256)(bool)"]
def transferFrom (src dst : Address) (amount : U256) : Tx (List Nat) := tarn_do
  let sender ← caller
  if sender ≠ PERMIT2 then
    let slot ← allowanceSlot src (Address.ofWord sender)
    let limit ← readSlot slot
    if limit ≠ INFINITE then
      Core.req (amount ≤ limit) InsufficientAllowance
      sstore slot (wsub limit.val amount.val)
  move src dst amount
  return [1]

/-! ### EIP-2612 -/

-- Spec.lean checks each of these against the text it is the hash of.
abbrev DOMAIN_TYPEHASH : Nat := 0x8b73c3c69bb8fe3d512ecc4cf759cc79239f7b179b0ffacaa9a75d522b39400f
abbrev VERSION_HASH : Nat := 0xc89efdaa54c0f20c7adf612882df0950f5a951637e0307cdcb4c672f298b8bc6
abbrev PERMIT_TYPEHASH : Nat := 0x6e71edae12b1b97f4d1f60370fef10105fa2faae0126114a169c64845d6126c9

/-- The domain of a token whose name has this hash, version "1". -/
def domain (nameHash : Nat) : Query Nat := tarn_do
  let chain ← View.chainid
  let self ← View.address
  Core.hashPacked [(DOMAIN_TYPEHASH, 0, 32), (nameHash, 0, 32), (VERSION_HASH, 0, 32), (chain, 0, 32),
    (self, 0, 32)]

@[external "nonces(address)(uint256)"]
def nonces (owner : Address) : Query U256 := tarn_do
  let slot ← nonceSlot owner
  View.readSlot slot

/-- ecrecover answers zero for a signature of nobody, which the original tells
    from its answer of no bytes. -/
def permitFor (nameHash : Nat) (owner spender : Address) (value deadline v : U256) (r s : Bytes32) :
    Tx Unit := tarn_do
  checkPermit2 spender value
  let now ← Tx.timestamp
  Core.req (now ≤ deadline.val) PermitExpired
  let slot ← nonceSlot owner
  let nonce ← readSlot slot
  let separator ← domain nameHash
  let body ← Core.hashPacked [(PERMIT_TYPEHASH, 0, 32), (owner.val, 0, 32), (spender.val, 0, 32),
    (value.val, 0, 32), (nonce.val, 0, 32), (deadline.val, 0, 32)]
  let digest ← Core.hashPacked [(0x1901, 30, 2), (separator, 0, 32), (body, 0, 32)]
  let signer ← Tx.recover digest v.val r.val s.val
  Core.req (signer ≠ 0) InvalidPermit
  Core.req (signer = owner.val) InvalidPermit
  sstore slot (wadd nonce.val 1)
  allow owner spender value

/-! What a file that imports this one may read through. -/

tx_inline slotOf
tx_inline balanceSlot
tx_inline nonceSlot
tx_inline allowanceSlot
tx_inline take
tx_inline give
tx_inline move
tx_inline mintTo
tx_inline burnFrom
tx_inline checkPermit2
tx_inline allow
tx_inline domain
tx_inline permitFor

end Token
