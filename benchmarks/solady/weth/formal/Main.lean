-- SPDX-License-Identifier: MIT
/- Solady's WETH: ether as an ERC-20 token. What the original logs for a deposit
   and a withdrawal is the `Transfer` of a mint and of a burn, and no event of
   its own as WETH9 has. -/
import Token

open Tarn hiding dispatch
open Tarn.Tx Token

error! ETHTransferFailed

-- The hash of the name.
abbrev NAME_HASH : Nat := 0x00cd3d46df44f2cbb950cf84eb2e92aa2ddd23195b1a009173ea59a063357ed3

@[external "name()(string)"]
def name : View (List Nat) := tarn_do
  return abiString! "Wrapped Ether"

@[external "symbol()(string)"]
def symbol : View (List Nat) := tarn_do
  return abiString! "WETH"

@[external "DOMAIN_SEPARATOR()(bytes32)"]
def separator : Query (List Nat) := tarn_do
  let hash ← domain NAME_HASH
  return [hash]

@[external "permit(address,address,uint256,uint256,uint8,bytes32,bytes32)()"]
def permit (owner spender : Address) (value deadline v : U256) (r s : Bytes32) : Tx Unit :=
  permitFor NAME_HASH owner spender value deadline v r s

@[external "deposit()()", payable]
def deposit : Tx Unit := tarn_do
  let sender ← caller
  let amount ← received
  mintTo (Address.ofWord sender) amount

/-- The tokens are gone before the ether is sent, so a receiver that calls back
    finds them gone. -/
@[external "withdraw(uint256)()"]
def withdraw (amount : U256) : Tx Unit := tarn_do
  let sender ← caller
  burnFrom (Address.ofWord sender) amount
  let gas ← Tx.gas
  let reply ← Tx.call sender amount.val gas []
  Core.req reply.1 ETHTransferFailed

/-- Ether that comes with no calldata is a deposit. -/
def topUp : Tx (List Nat) := tarn_do
  deposit
  return []

tx_dispatch dispatch [
  name, symbol, decimals, totalSupply, balanceOf, allowance, approve, transfer, transferFrom,
  nonces, permit, separator, deposit, withdraw] receive topUp
