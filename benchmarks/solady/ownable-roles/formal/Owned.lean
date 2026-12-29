-- SPDX-License-Identifier: MIT
/- Ownable.sol of Solady: an owner, and a handover that the next owner asks for
   and the owner completes. The slots, the errors and the events are those of
   the original, so that one can stand behind a proxy of the other. Main.lean
   says which contract it is, and ownable-roles has a copy of this file. -/
import Tarn.Tx.Dispatch
import Tarn.Tx.Constructor

open Tarn hiding dispatch
open Tarn.Tx

error! Unauthorized
error! NewOwnerIsZeroAddress
error! NoHandoverRequest

event! OwnershipTransferred (indexed oldOwner : Address) (indexed newOwner : Address)
event! OwnershipHandoverRequested (indexed pendingOwner : Address)
event! OwnershipHandoverCanceled (indexed pendingOwner : Address)

namespace Owned

/-- The slot of the owner: the bits of `0x8b78c6d8` turned. -/
abbrev OWNER : Nat := 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffff74873927

/-- The slot of what a seed keeps for an account: the hash of the 20 bytes of
    the account, eight zeros and the four bytes of the seed. -/
def slotOf (seed : Nat) (who : Address) : Query Nat :=
  Core.hashPacked [(who.val, 12, 20), (seed, 20, 12)]

/-- Until when the owner can complete the handover to an account. -/
def handoverSlot (pending : Address) : Query Nat := slotOf 0x389a75e1 pending

/-- How long a request lasts: 48 hours. -/
def handoverValidFor : Nat := 172800

def only : Tx Unit := tarn_do
  let sender ← caller
  let owner ← readSlot OWNER
  Core.req (sender = owner.val) Unauthorized

def setOwner (next : Address) : Tx Unit := tarn_do
  let old ← readSlot OWNER
  OwnershipTransferred.emit (Address.ofWord old.val) next
  sstore OWNER next.val

/-- For a constructor. Solady logs the zero address as the owner before. -/
def setFirst (first : Address) : Tx Unit := tarn_do
  sstore OWNER first.val
  OwnershipTransferred.emit 0 first

@[external "transferOwnership(address)()", payable]
def transferOwnership (newOwner : Address) : Tx Unit := tarn_do
  only
  Core.req (newOwner ≠ 0) NewOwnerIsZeroAddress
  setOwner newOwner

@[external "renounceOwnership()()", payable]
def renounceOwnership : Tx Unit := tarn_do
  only
  setOwner 0

@[external "requestOwnershipHandover()()", payable]
def requestOwnershipHandover : Tx Unit := tarn_do
  let sender ← caller
  let now ← Tx.timestamp
  let slot ← handoverSlot (Address.ofWord sender)
  sstore slot (wadd now handoverValidFor)
  OwnershipHandoverRequested.emit (Address.ofWord sender)

@[external "cancelOwnershipHandover()()", payable]
def cancelOwnershipHandover : Tx Unit := tarn_do
  let sender ← caller
  let slot ← handoverSlot (Address.ofWord sender)
  sstore slot 0
  OwnershipHandoverCanceled.emit (Address.ofWord sender)

@[external "completeOwnershipHandover(address)()", payable]
def completeOwnershipHandover (pendingOwner : Address) : Tx Unit := tarn_do
  only
  let slot ← handoverSlot pendingOwner
  let expires ← readSlot slot
  let now ← Tx.timestamp
  Core.req (now ≤ expires.val) NoHandoverRequest
  sstore slot 0
  setOwner pendingOwner

@[external "owner()(address)"]
def owner : View (List Nat) := tarn_do
  let word ← View.readSlot OWNER
  return [(Address.ofWord word.val).val]

@[external "ownershipHandoverExpiresAt(address)(uint256)"]
def ownershipHandoverExpiresAt (pendingOwner : Address) : Query U256 := tarn_do
  let slot ← handoverSlot pendingOwner
  View.readSlot slot

/-! What a file that imports this one may read through. -/

tx_inline slotOf
tx_inline handoverSlot
tx_inline only
tx_inline setOwner
tx_inline setFirst

end Owned
