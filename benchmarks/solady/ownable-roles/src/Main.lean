import Tarn
-- SPDX-License-Identifier: MIT
/- Solady's OwnableRoles as a contract: Ownable and 256 roles for each account,
   one bit each. The last three methods do nothing but what the modifiers of the
   original do, `onlyRoles`, `onlyOwnerOrRoles` and `onlyRolesOrOwner`, which a
   contract that inherits it puts before its own methods. -/
import Owned

open Tarn hiding dispatch
open Tarn.Tx Owned

event! RolesUpdated (indexed user : Address) (indexed roles : U256)

namespace Roles

def roleSlot (user : Address) : Query Nat := slotOf 0x8b78c6d8 user

def grant (user : Address) (roles : U256) : Tx Unit := tarn_do
  let slot ← roleSlot user
  let old ← readSlot slot
  let new := wor old.val roles.val
  sstore slot new
  RolesUpdated.emit user (Word256.ofNat new)

def remove (user : Address) (roles : U256) : Tx Unit := tarn_do
  let slot ← roleSlot user
  let old ← readSlot slot
  let new := wxor old.val (wand old.val roles.val)
  sstore slot new
  RolesUpdated.emit user (Word256.ofNat new)

@[payable]
def grantRoles (user : Address) (roles : U256) : Tx Unit := tarn_do
  only
  grant user roles

@[payable]
def revokeRoles (user : Address) (roles : U256) : Tx Unit := tarn_do
  only
  remove user roles

@[payable]
def renounceRoles (roles : U256) : Tx Unit := tarn_do
  let sender ← caller
  remove (Address.ofWord sender) roles

def rolesOf (user : Address) : Query U256 := tarn_do
  let slot ← roleSlot user
  View.readSlot slot

def hasAnyRole (user : Address) (roles : U256) : Query (List Nat) := tarn_do
  let held ← rolesOf user
  if wand held.val roles.val = 0 then
    return [0]
  return [1]

def hasAllRoles (user : Address) (roles : U256) : Query (List Nat) := tarn_do
  let held ← rolesOf user
  if wand held.val roles.val = roles.val then
    return [1]
  return [0]

def checkRoles (roles : U256) : Query (List Nat) := tarn_do
  let sender ← View.caller
  let held ← rolesOf (Address.ofWord sender)
  Core.req (wand held.val roles.val ≠ 0) Unauthorized
  return []

def checkOwnerOrRoles (roles : U256) : Query (List Nat) := tarn_do
  let sender ← View.caller
  let owner ← View.readSlot OWNER
  if sender ≠ owner.val then
    let held ← rolesOf (Address.ofWord sender)
    Core.req (wand held.val roles.val ≠ 0) Unauthorized
  return []

def checkRolesOrOwner (roles : U256) : Query (List Nat) := tarn_do
  let sender ← View.caller
  let held ← rolesOf (Address.ofWord sender)
  if wand held.val roles.val = 0 then
    let owner ← View.readSlot OWNER
    Core.req (sender = owner.val) Unauthorized
  return []

end Roles

open Roles

contract dispatch [
  transferOwnership, renounceOwnership, requestOwnershipHandover, cancelOwnershipHandover,
  completeOwnershipHandover, owner "owner()(address)", ownershipHandoverExpiresAt,
  grantRoles "grantRoles(address,uint256)()", revokeRoles "revokeRoles(address,uint256)()", renounceRoles "renounceRoles(uint256)()", rolesOf "rolesOf(address)(uint256)", hasAnyRole "hasAnyRole(address,uint256)(bool)", hasAllRoles "hasAllRoles(address,uint256)(bool)",
  checkRoles "checkRoles(uint256)()", checkOwnerOrRoles "checkOwnerOrRoles(uint256)()", checkRolesOrOwner "checkRolesOrOwner(uint256)()"]

def construct (first : Address) : Tx Unit := setFirst first

tx_constructor create := construct
