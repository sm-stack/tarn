-- SPDX-License-Identifier: MIT
/- Solady's ERC20 as a token that anyone can mint, like the mock in the tests of
   the original: `mint` and `burn` are there for `_mint` and `_burn`. It is no
   token to deploy as it is. -/
import Token

open Tarn hiding dispatch
open Tarn.Tx Token

-- The hash of the name.
abbrev NAME_HASH : Nat := 0x1317f51c845ce3bfb7c268e5337a825f12f3d0af9584c2bbfbf4e64e314eaf73

@[external "name()(string)"]
def name : View (List Nat) := tarn_do
  return abiString! "Token"

@[external "symbol()(string)"]
def symbol : View (List Nat) := tarn_do
  return abiString! "TKN"

@[external "DOMAIN_SEPARATOR()(bytes32)"]
def separator : Query (List Nat) := tarn_do
  let hash ← domain NAME_HASH
  return [hash]

@[external "permit(address,address,uint256,uint256,uint8,bytes32,bytes32)()"]
def permit (owner spender : Address) (value deadline v : U256) (r s : Bytes32) : Tx Unit :=
  permitFor NAME_HASH owner spender value deadline v r s

@[external "mint(address,uint256)()"]
def mint (to : Address) (amount : U256) : Tx Unit := mintTo to amount

/-- Burns what the caller holds. -/
@[external "burn(uint256)()"]
def burn (amount : U256) : Tx Unit := tarn_do
  let sender ← caller
  burnFrom (Address.ofWord sender) amount

tx_dispatch dispatch [
  name, symbol, decimals, totalSupply, balanceOf, allowance, approve, transfer, transferFrom,
  nonces, permit, separator, mint, burn]
