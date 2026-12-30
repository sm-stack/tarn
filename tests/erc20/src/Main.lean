import Tarn

open Tarn hiding dispatch
open Tarn.Tx

storage! Ledger {
  totalSupply : U256,
  initialized : Bool,
  balances : Mapping Address U256,
  allowances : Mapping Address (Mapping Address U256)
}

event! Transfer (indexed from : Address) (indexed to : Address) (value : U256)
event! Approval (indexed owner : Address) (indexed spender : Address) (value : U256)

-- For a proxy or a factory without constructor data. After `construct` it
-- can only revert.
def initToken (owner : Address) (amount : U256) : Tx (List Nat) := tarn_do
  let used ← Ledger.initialized.get
  Core.req (!used) []
  Ledger.initialized.set true
  Ledger.totalSupply.set amount
  Ledger.balances.set owner amount
  Transfer.emit 0 owner amount
  return [1]

def totalSupply : View U256 := Ledger.totalSupply.get

def balanceOf (who : Address) : View U256 := Ledger.balances.get who

def allowance (owner spender : Address) : View U256 := Ledger.allowances.get owner spender

def name : View (List Nat) := tarn_do
  return abiString! "Reference"

def symbol : View (List Nat) := tarn_do
  return abiString! "REF"

def decimals : View (List Nat) := tarn_do
  return [18]

-- Reload after the debit so self-transfers restore the balance.
def moveTokens (src dst : Address) (amount : U256) : Tx (List Nat) := tarn_do
  let bal ← Ledger.balances.get src
  let debit ← bal - amount
  Ledger.balances.set src debit
  let old ← Ledger.balances.get dst
  let credit ← old + amount
  Ledger.balances.set dst credit
  Transfer.emit src dst amount
  return [1]

def transfer (dst : Address) (amount : U256) : Tx (List Nat) := tarn_do
  let sender ← caller
  moveTokens (Address.ofWord sender) dst amount

def approve (spender : Address) (amount : U256) : Tx (List Nat) := tarn_do
  let sender ← caller
  Ledger.allowances.set (Address.ofWord sender) spender amount
  Approval.emit (Address.ofWord sender) spender amount
  return [1]

def transferFrom (src dst : Address) (amount : U256) : Tx (List Nat) := tarn_do
  let sender ← caller
  let limit ← Ledger.allowances.get src (Address.ofWord sender)
  if limit.val = U256.max.val then
    moveTokens src dst amount
  else
    let remaining ← limit - amount
    Ledger.allowances.set src (Address.ofWord sender) remaining
    moveTokens src dst amount

tx_inline moveTokens

set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

contract dispatch [initToken "initialize(address,uint256)(bool)", totalSupply, balanceOf, allowance, transfer "transfer(address,uint256)(bool)", approve "approve(address,uint256)(bool)",
  transferFrom "transferFrom(address,address,uint256)(bool)", name "name()(string)", symbol "symbol()(string)", decimals "decimals()(uint8)"]

-- The creation transaction itself mints, so nobody can come first.
def construct (owner : Address) (amount : U256) : Tx Unit := tarn_do
  Ledger.initialized.set true
  Ledger.totalSupply.set amount
  Ledger.balances.set owner amount
  Transfer.emit 0 owner amount

tx_constructor create := construct
