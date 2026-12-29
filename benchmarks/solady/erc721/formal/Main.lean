-- SPDX-License-Identifier: MIT
/- ERC721.sol of Solady as a token to test with: anyone may mint, the name and
   the symbol are "Token" and "TKN", and every token has the same URI. The slots,
   the errors, the events and the order of the checks are those of the original.
   The upper bits of a word with an owner or a balance are for a contract that
   inherits the original. No method here reads them or changes them. -/
import Tarn.Tx.Dispatch

open Tarn hiding dispatch
open Tarn.Tx

error! NotOwnerNorApproved
error! TokenDoesNotExist
error! TokenAlreadyExists
error! BalanceQueryForZeroAddress
error! TransferToZeroAddress
error! TransferFromIncorrectOwner
error! AccountBalanceOverflow
error! TransferToNonERC721ReceiverImplementer

event! Transfer (indexed from : Address) (indexed to : Address) (indexed id : U256)
event! Approval (indexed owner : Address) (indexed account : Address) (indexed id : U256)
event! ApprovalForAll (indexed owner : Address) (indexed operator : Address) (isApproved : Bool)

namespace Nft

/-! ### Where the storage lies -/

-- The two constants of the original. The first is for the front of a hash.
abbrev SEED : Nat := 0x7d8825530a5a2e7a * 2^192
abbrev SEED_MASKED : Nat := 0x0a5a2e7a00000000

/-- The slot of a token: the hash of the upper 28 bytes of its number and four
    bytes of a seed, and twice the number. The slot after it has the account that
    is approved for the token. -/
def tokenSlot (id : U256) : Query Nat := tarn_do
  let hash ← Core.hashPacked [(id.val, 0, 28), (SEED, 0, 4)]
  return wadd id.val (wadd id.val hash)

/-- The hash of the account, four bytes of a seed and four zeros. -/
def balanceSlot (who : Address) : Query Nat :=
  Core.hashPacked [(who.val, 12, 20), (SEED_MASKED, 24, 8)]

/-- The same bytes and then the operator. -/
def operatorSlot (owner operator : Address) : Query Nat :=
  Core.hashPacked [(owner.val, 12, 20), (SEED_MASKED, 24, 8), (operator.val, 12, 20)]

/-- An account has at most this many tokens. -/
abbrev MOST : Nat := 0xffffffff

abbrev ADDRESS : Nat := 2^160 - 1

/-- The owner in the word of a token, zero for a token that nobody has. -/
def ownerIn (packed : U256) : Address := Address.ofWord packed.val

/-! ### What the methods are made of -/

/-- One token fewer. The word of an account that has one does not wrap. -/
def lose (who : Address) : Tx Unit := tarn_do
  let slot ← balanceSlot who
  let packed ← readSlot slot
  sstore slot (wsub packed.val 1)

/-- One token more. -/
def gain (who : Address) : Tx Unit := tarn_do
  let slot ← balanceSlot who
  let packed ← readSlot slot
  let after := wadd packed.val 1
  Core.req (who ≠ 0) TransferToZeroAddress
  Core.req (wand after MOST ≠ 0) AccountBalanceOverflow
  sstore slot after

/-- Whether `by_` may move the tokens of `owner`, or this one alone. -/
def checkMay (by_ owner : Address) (approved : U256) : Tx Unit := tarn_do
  if by_ ≠ owner ∧ by_.val ≠ approved.val then
    let slot ← operatorSlot owner by_
    let every ← readSlot slot
    Core.req (every ≠ 0) NotOwnerNorApproved

/-- Nobody is approved for the token any more. -/
def clear (slot : Nat) (approved : U256) : Tx Unit := tarn_do
  if approved ≠ 0 then
    sstore slot 0

def move (src dst : Address) (id : U256) : Tx Unit := tarn_do
  let sender ← caller
  let slot ← tokenSlot id
  let packed ← readSlot slot
  let owner := ownerIn packed
  Core.req (owner ≠ 0) TokenDoesNotExist
  Core.req (owner = src) TransferFromIncorrectOwner
  let approved ← readSlot (wadd 1 slot)
  checkMay (Address.ofWord sender) src approved
  clear (wadd 1 slot) approved
  sstore slot (wxor packed.val (wxor src.val dst.val))
  lose src
  gain dst
  Transfer.emit src dst id

def mintTo (dst : Address) (id : U256) : Tx Unit := tarn_do
  let slot ← tokenSlot id
  let packed ← readSlot slot
  Core.req (ownerIn packed = 0) TokenAlreadyExists
  sstore slot (wor packed.val dst.val)
  gain dst
  Transfer.emit 0 dst id

def burnBy (by_ : Address) (id : U256) : Tx Unit := tarn_do
  let slot ← tokenSlot id
  let packed ← readSlot slot
  let owner := ownerIn packed
  Core.req (owner ≠ 0) TokenDoesNotExist
  let approved ← readSlot (wadd 1 slot)
  checkMay by_ owner approved
  clear (wadd 1 slot) approved
  sstore slot (wxor packed.val owner.val)
  lose owner
  Transfer.emit owner 0 id

/-- Asks a receiver that has code whether it takes the token. Its own error is
    passed on, and any other answer than the selector of `onERC721Received` is an
    error of this contract. -/
def checkReceived (src dst : Address) (id : U256) (length : Nat) (data : List Nat) : Tx Unit := tarn_do
  let code ← codeSize dst.val
  if code ≠ 0 then
    let sender ← caller
    let gas ← Tx.gas
    let reply ← Tx.call dst.val 0 gas (callData 0x150b7a02 [sender, src.val, id.val, 128, length] ++ data)
    let size ← replySize reply.2
    if reply.1 then
      Core.req (32 ≤ size) TransferToNonERC721ReceiverImplementer
      let word ← replyWord reply.2 0
      Core.req (word.val = 0x150b7a02 * 2^224) TransferToNonERC721ReceiverImplementer
    else
      if size = 0 then
        throw TransferToNonERC721ReceiverImplementer
      bubble reply.2

/-! ### ERC-721 -/

@[external "name()(string)"]
def name : View (List Nat) := tarn_do
  return abiString! "Token"

@[external "symbol()(string)"]
def symbol : View (List Nat) := tarn_do
  return abiString! "TKN"

def existing (id : U256) : Query (Nat × U256) := tarn_do
  let slot ← tokenSlot id
  let packed ← View.readSlot slot
  Core.req (ownerIn packed ≠ 0) TokenDoesNotExist
  return (slot, packed)

@[external "tokenURI(uint256)(string)"]
def tokenURI (id : U256) : Query (List Nat) := tarn_do
  let _ ← existing id
  return abiString! "ipfs://token"

@[external "ownerOf(uint256)(address)"]
def ownerOf (id : U256) : Query (List Nat) := tarn_do
  let (_, packed) ← existing id
  return [(ownerIn packed).val]

@[external "balanceOf(address)(uint256)"]
def balanceOf (owner : Address) : Query (List Nat) := tarn_do
  Core.req (owner ≠ 0) BalanceQueryForZeroAddress
  let slot ← balanceSlot owner
  let packed ← View.readSlot slot
  return [wand packed.val MOST]

@[external "getApproved(uint256)(address)"]
def getApproved (id : U256) : Query (List Nat) := tarn_do
  let (slot, _) ← existing id
  let approved ← View.readSlot (wadd 1 slot)
  return [(Address.ofWord approved.val).val]

@[external "isApprovedForAll(address,address)(bool)"]
def isApprovedForAll (owner operator : Address) : Query (List Nat) := tarn_do
  let slot ← operatorSlot owner operator
  let every ← View.readSlot slot
  if every = 0 then
    return [0]
  return [1]

/-- It reads its calldata itself, since a parameter of the table is no `bytes4`:
    a word with nothing behind its first four bytes. -/
@[external "supportsInterface(bytes4)(bool)"]
def supportsInterface : Query (List Nat) := tarn_do
  let size ← Core.callSize
  Core.req (36 ≤ size) []
  let word ← View.argument 4
  Core.req (wand word.val (2^224 - 1) = 0) []
  let id := wshr 224 word.val
  return [wor (wor (weq id 0x01ffc9a7) (weq id 0x80ac58cd)) (weq id 0x5b5e139f)]

@[external "approve(address,uint256)()", payable]
def approve (account : Address) (id : U256) : Tx Unit := tarn_do
  let sender ← caller
  let slot ← tokenSlot id
  let packed ← readSlot slot
  let owner := ownerIn packed
  Core.req (owner ≠ 0) TokenDoesNotExist
  if Address.ofWord sender ≠ owner then
    let mine ← operatorSlot owner (Address.ofWord sender)
    let every ← readSlot mine
    Core.req (every ≠ 0) NotOwnerNorApproved
  sstore (wadd 1 slot) account.val
  Approval.emit owner account id

@[external "setApprovalForAll(address,bool)()"]
def setApprovalForAll (operator : Address) (isApproved : Bool) : Tx Unit := tarn_do
  let sender ← caller
  let slot ← operatorSlot (Address.ofWord sender) operator
  sstore slot isApproved.toNat
  ApprovalForAll.emit (Address.ofWord sender) operator isApproved

@[external "transferFrom(address,address,uint256)()", payable]
def transferFrom (src dst : Address) (id : U256) : Tx Unit := move src dst id

@[external "safeTransferFrom(address,address,uint256)()", payable]
def safeTransferFrom (src dst : Address) (id : U256) : Tx Unit := tarn_do
  move src dst id
  checkReceived src dst id 0 []

@[external "safeTransferFrom(address,address,uint256,bytes)()", payable]
def safeTransferFromWith (src dst : Address) (id : U256) (data : CallBytes) : Tx Unit := tarn_do
  let bytes ← data.bytes
  move src dst id
  checkReceived src dst id data.len bytes

/-! ### What the test token adds -/

@[external "mint(address,uint256)()"]
def mint (dst : Address) (id : U256) : Tx Unit := mintTo dst id

@[external "safeMint(address,uint256,bytes)()"]
def safeMint (dst : Address) (id : U256) (data : CallBytes) : Tx Unit := tarn_do
  let bytes ← data.bytes
  mintTo dst id
  checkReceived 0 dst id data.len bytes

@[external "burn(uint256)()"]
def burn (id : U256) : Tx Unit := tarn_do
  let sender ← caller
  burnBy (Address.ofWord sender) id

end Nft

open Nft

tx_dispatch dispatch [
  name, symbol, tokenURI, ownerOf, balanceOf, getApproved, isApprovedForAll, raw supportsInterface,
  approve, setApprovalForAll, transferFrom, safeTransferFrom, safeTransferFromWith,
  mint, safeMint, burn]
