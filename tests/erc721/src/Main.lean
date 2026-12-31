/- The transfer half of ERC-721. There are no operators, no safe transfer
   with its call of the receiver, no metadata and no ERC-165. -/
import Tarn

open Tarn hiding dispatch
open Tarn.Tx

immutables! Config { minter : Address }

storage! Nft {
  owners : Mapping U256 Address,
  balances : Mapping Address U256,
  approvals : Mapping U256 Address
}

event! Transfer (indexed from : Address) (indexed to : Address) (indexed id : U256)
event! Approval (indexed owner : Address) (indexed approved : Address) (indexed id : U256)

def balanceOf (who : Address) : Tx U256 := tarn_do
  Core.req (decide (0 < who.val)) []
  Nft.balances.get who

def ownerOf (id : U256) : Tx (List Nat) := tarn_do
  let owner ← Nft.owners.get id
  Core.req (decide (0 < owner.val)) []
  return [owner.val]

def getApproved (id : U256) : Tx (List Nat) := tarn_do
  let owner ← Nft.owners.get id
  Core.req (decide (0 < owner.val)) []
  let who ← Nft.approvals.get id
  return [who.val]

-- The caller is nobody's zero address, so this also asks for a token.
def approve (who : Address) (id : U256) : Tx (List Nat) := tarn_do
  let sender ← caller
  let owner ← Nft.owners.get id
  Core.req (decide (0 < owner.val)) []
  Core.req (decide (owner.val = sender)) []
  Nft.approvals.set id who
  Approval.emit owner who id
  return []

def transferFrom (src dst : Address) (id : U256) : Tx (List Nat) := tarn_do
  let sender ← caller
  let owner ← Nft.owners.get id
  Core.req (decide (0 < owner.val)) []
  Core.req (decide (owner.val = src.val)) []
  Core.req (decide (0 < dst.val)) []
  let approved ← Nft.approvals.get id
  Core.req (decide (0 < wor (weq sender src.val) (weq sender approved.val))) []
  Nft.approvals.set id 0
  -- Reload after the debit, so that a transfer to its owner changes nothing.
  let held ← Nft.balances.get src
  let debit ← held - (1 : U256)
  Nft.balances.set src debit
  let old ← Nft.balances.get dst
  let credit ← old + (1 : U256)
  Nft.balances.set dst credit
  Nft.owners.set id dst
  Transfer.emit src dst id
  return []

def mint (dst : Address) (id : U256) : Tx (List Nat) := tarn_do
  let sender ← caller
  let minter ← Config.minter
  Core.req (sender = minter.val) []
  Core.req (decide (0 < dst.val)) []
  let owner ← Nft.owners.get id
  Core.req (decide (owner.val = 0)) []
  let old ← Nft.balances.get dst
  let credit ← old + (1 : U256)
  Nft.balances.set dst credit
  Nft.owners.set id dst
  Transfer.emit 0 dst id
  return []

set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

contract dispatch [balanceOf "balanceOf(address)(uint256)", ownerOf "ownerOf(uint256)(address)", getApproved "getApproved(uint256)(address)", approve "approve(address,uint256)()", transferFrom "transferFrom(address,address,uint256)()", mint "mint(address,uint256)()"]

def construct (minter : Address) : Tx (List Nat) := tarn_do
  return Config.words minter

tx_constructor create := construct
