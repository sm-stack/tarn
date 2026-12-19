import Tarn.TxProto.Reader
import Tarn.TxProto.Timer
import Tarn.TxProto.Schema

open Tarn hiding dispatch
open Tarn.TxProto

storage! Ledger {
  totalSupply : U256,
  initialized : Bool,
  balances : Mapping Address U256,
  allowances : Mapping Address (Mapping Address U256)
}

event! Transfer (indexed from : Address) (indexed to : Address) (value : U256)
event! Approval (indexed owner : Address) (indexed spender : Address) (value : U256)

-- The deployment factory must invoke this in the creation transaction.
def initToken : Tx (List Nat) := tarn_do
  let size ← Core.callSize
  Core.req (decide (size = 68)) []
  let owner ← Core.callWord 4
  Core.req (decide (owner ≤ 0xffffffffffffffffffffffffffffffffffffffff)) []
  let amount ← argument 36
  let flag ← sload Ledger.initialized
  Core.req (decide (flag = 0)) []
  let key ← Ledger.balances owner
  sstore Ledger.initialized 1
  sstore Ledger.totalSupply amount.val
  sstore key amount.val
  Transfer 0 owner amount
  return [1]

def totalSupply : Tx (List Nat) := tarn_do
  let size ← Core.callSize
  Core.req (decide (size = 4)) []
  let supply ← sload Ledger.totalSupply
  return [supply]

def balanceOf : Tx (List Nat) := tarn_do
  let size ← Core.callSize
  Core.req (decide (size = 36)) []
  let who ← Core.callWord 4
  Core.req (decide (who ≤ 0xffffffffffffffffffffffffffffffffffffffff)) []
  let key ← Ledger.balances who
  let bal ← sload key
  return [bal]

def allowance : Tx (List Nat) := tarn_do
  let size ← Core.callSize
  Core.req (decide (size = 68)) []
  let owner ← Core.callWord 4
  Core.req (decide (owner ≤ 0xffffffffffffffffffffffffffffffffffffffff)) []
  let spender ← Core.callWord 36
  Core.req (decide (spender ≤ 0xffffffffffffffffffffffffffffffffffffffff)) []
  let key ← Ledger.allowances owner spender
  let limit ← sload key
  return [limit]

-- Read the credit after the debit so that self-transfers restore the balance.
def moveTokens (src dst : Nat) (amount : U256) : Tx (List Nat) := tarn_do
  let debitKey ← Ledger.balances src
  let bal ← readSlot debitKey
  let debit ← bal - amount
  sstore debitKey debit.val
  let creditKey ← Ledger.balances dst
  let old ← readSlot creditKey
  let credit ← old + amount
  sstore creditKey credit.val
  Transfer src dst amount
  return [1]

def transfer : Tx (List Nat) := tarn_do
  let size ← Core.callSize
  Core.req (decide (size = 68)) []
  let sender ← caller
  let dst ← Core.callWord 4
  Core.req (decide (dst ≤ 0xffffffffffffffffffffffffffffffffffffffff)) []
  let amount ← argument 36
  moveTokens sender dst amount

def approve : Tx (List Nat) := tarn_do
  let size ← Core.callSize
  Core.req (decide (size = 68)) []
  let sender ← caller
  let spender ← Core.callWord 4
  Core.req (decide (spender ≤ 0xffffffffffffffffffffffffffffffffffffffff)) []
  let amount ← argument 36
  let key ← Ledger.allowances sender spender
  sstore key amount.val
  Approval sender spender amount
  return [1]

def transferFrom : Tx (List Nat) := tarn_do
  let size ← Core.callSize
  Core.req (decide (size = 100)) []
  let sender ← caller
  let src ← Core.callWord 4
  Core.req (decide (src ≤ 0xffffffffffffffffffffffffffffffffffffffff)) []
  let dst ← Core.callWord 36
  Core.req (decide (dst ≤ 0xffffffffffffffffffffffffffffffffffffffff)) []
  let amount ← argument 68
  let key ← Ledger.allowances src sender
  let limit ← readSlot key
  if limit.val = U256.max.val then
    moveTokens src dst amount
  else
    let remaining ← limit - amount
    sstore key remaining.val
    moveTokens src dst amount

def dispatch : Tx (List Nat) := tarn_do
  let value ← Core.callValue
  Core.req (decide (value = 0)) []
  let first ← Core.callWord 0
  let sel ← selector first
  if sel = 0xcd6dc687 then initToken
  else if sel = 0x18160ddd then totalSupply
  else if sel = 0x70a08231 then balanceOf
  else if sel = 0xdd62ed3e then allowance
  else if sel = 0xa9059cbb then transfer
  else if sel = 0x095ea7b3 then approve
  else if sel = 0x23b872dd then transferFrom
  else throw []

set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 99000

#measure_tx transferReader in
plain_kernel transfer

#measure_tx dispatchReader in
plain_kernel dispatch
