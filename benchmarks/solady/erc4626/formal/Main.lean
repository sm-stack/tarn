-- SPDX-License-Identifier: MIT
/- ERC4626.sol of Solady: a vault for one ERC-20 token whose shares are the
   token of Token.lean. What a contract may override is as in the original:
   virtual shares, 18 decimals and no limit on a deposit. Its constructor names
   the asset, which the original leaves to the contract that inherits it. -/
import Token
import Words
import Tarn.Tx.Constructor
import Tarn.Tx.Std.SafeERC20

open Tarn hiding dispatch
open Tarn.Tx Token

error! WithdrawMoreThanMax
error! RedeemMoreThanMax
error! TransferFromFailed
error! TransferFailed
error! FullMulDivFailed

event! Deposit (indexed by_ : Address) (indexed owner : Address) (assets : U256) (shares : U256)
event! Withdraw (indexed by_ : Address) (indexed to : Address) (indexed owner : Address) (assets : U256) (shares : U256)

-- Written into the code by the constructor.
immutables! Config { asset : Address }

namespace Solady

/-! ### Quotients of 512 bits, as in FixedPointMathLib.sol -/

/-- One step to the inverse of `d` modulo 2^256. -/
def better (d inv : U256) : U256 := mul inv (sub 2 (mul d inv))

/-- `x * y / d`, rounded down. The method is that of Remco Bloemen
    (https://2π.com/21/muldiv, MIT). fixed-point has the same one. -/
def quotient (x y d : U256) : Query U256 := do
  let z := mul x y
  -- The product is a word and `d` is not 0.
  if mul (or (iszero x) (eq (div z x) y)) d ≠ 0 then return div z d
  let mm := mulmod x y U256.max
  let p1 := sub mm (add z (lt mm z))
  if ¬ p1 < d then throw FullMulDivFailed
  -- Less the remainder, the product is a multiple of `d`.
  let r := mulmod x y d
  -- `d` is `t` times an odd number, with `t` a power of 2.
  let t := and d (sub 0 d)
  let d := div d t
  -- The first inverse has 4 bits right.
  let inv := xor 2 (mul 3 d)
  let inv := better d inv
  let inv := better d inv
  let inv := better d inv
  let inv := better d inv
  let inv := better d inv
  return mul (or (mul (sub p1 (lt z r)) (add (div (sub 0 t) t) 1)) (div (sub z r) t)) (better d inv)

/-- The same, rounded up. -/
def quotientUp (x y d : U256) : Query U256 := do
  let z ← quotient x y d
  if mulmod x y d = 0 then return z
  let z := add z 1
  if z = 0 then throw FullMulDivFailed
  return z

/-- One more than a number, which wraps. -/
def inc (x : U256) : U256 := add x 1

end Solady

namespace Vault4626
open Solady (quotient quotientUp inc)

/-! ### Assets and shares -/

/-- What the asset says that this contract has, and zero where it does not
    answer with a word. The gas `W - 2` is all there is. -/
def assetsHeld : Query U256 := tarn_do
  let token ← Config.asset
  let self ← View.address
  let reply ← Query.static token.val (W - 2) (callData 0x70a08231 [self])
  let size ← Query.replySize reply.2
  if reply.1 ∧ 32 ≤ size then
    let word ← Query.replyWord reply.2 0
    return word
  return 0

/-- The shares that `assets` are worth, rounded down. -/
def sharesOf (assets : U256) : Query U256 := do
  let supply ← View.readSlot SUPPLY
  let shares ← supply + (1 : U256)
  let held ← assetsHeld
  quotient assets shares (inc held)

def sharesOfUp (assets : U256) : Query U256 := do
  let supply ← View.readSlot SUPPLY
  let shares ← supply + (1 : U256)
  let held ← assetsHeld
  quotientUp assets shares (inc held)

/-- The assets that `shares` are worth, rounded down. -/
def assetsOf (shares : U256) : Query U256 := do
  let held ← assetsHeld
  let assets ← held + (1 : U256)
  let supply ← View.readSlot SUPPLY
  quotient shares assets (inc supply)

def assetsOfUp (shares : U256) : Query U256 := do
  let held ← assetsHeld
  let assets ← held + (1 : U256)
  let supply ← View.readSlot SUPPLY
  quotientUp shares assets (inc supply)

/-! ### Calls of the asset -/

/-- A call of the asset counts if it did not fail and its answer is the word 1,
    or is empty and the asset has code. -/
def callAsset (selector : Nat) (args refusal : List Nat) : Tx Unit := tarn_do
  let token ← Config.asset
  let gas ← Tx.gas
  let reply ← Tx.call token.val 0 gas (callData selector args)
  Core.req reply.1 refusal
  Std.SafeERC20.answered token reply.2 refusal

/-- The assets come first, so a token that calls back finds the shares not made
    yet. -/
def enter (to : Address) (assets shares : U256) : Tx Unit := tarn_do
  let sender ← caller
  let self ← address
  callAsset 0x23b872dd [sender, self, assets.val] TransferFromFailed
  mintTo to shares
  Deposit.emit (Address.ofWord sender) to assets shares

/-- An allowance of somebody else's shares, which an infinite one and that of
    Permit2 do not lose. -/
def spend (owner spender : Address) (shares : U256) : Tx Unit := tarn_do
  if spender.val ≠ PERMIT2 then
    let slot ← allowanceSlot owner spender
    let limit ← readSlot slot
    if limit ≠ INFINITE then
      Core.req (shares ≤ limit) InsufficientAllowance
      sstore slot (wsub limit.val shares.val)

/-- The shares are gone before the assets are. -/
def leave (to owner : Address) (assets shares : U256) : Tx Unit := tarn_do
  let sender ← caller
  if Address.ofWord sender ≠ owner then
    spend owner (Address.ofWord sender) shares
  burnFrom owner shares
  callAsset 0xa9059cbb [to.val, assets.val] TransferFailed
  Withdraw.emit (Address.ofWord sender) to owner assets shares

/-! ### ERC-4626 -/

@[external "name()(string)"]
def name : View (List Nat) := tarn_do
  return abiString! "Vault Token"

@[external "symbol()(string)"]
def symbol : View (List Nat) := tarn_do
  return abiString! "vTKN"

-- The hash of the name.
abbrev NAME_HASH : Nat := 0xa9019b90ec74aa58d626c89ebfe7b48d45a738cc879b62434a6c7016200e9bea

@[external "DOMAIN_SEPARATOR()(bytes32)"]
def separator : Query (List Nat) := tarn_do
  let hash ← domain NAME_HASH
  return [hash]

@[external "permit(address,address,uint256,uint256,uint8,bytes32,bytes32)()"]
def permit (owner spender : Address) (value deadline v : U256) (r s : Bytes32) : Tx Unit :=
  permitFor NAME_HASH owner spender value deadline v r s

@[external "asset()(address)"]
def assetOf : View (List Nat) := tarn_do
  let token ← Config.asset
  return [token.val]

@[external "totalAssets()(uint256)"]
def totalAssets : Query U256 := assetsHeld

@[external "convertToShares(uint256)(uint256)"]
def convertToShares (assets : U256) : Query U256 := sharesOf assets

@[external "convertToAssets(uint256)(uint256)"]
def convertToAssets (shares : U256) : Query U256 := assetsOf shares

@[external "previewDeposit(uint256)(uint256)"]
def previewDeposit (assets : U256) : Query U256 := sharesOf assets

@[external "previewMint(uint256)(uint256)"]
def previewMint (shares : U256) : Query U256 := assetsOfUp shares

@[external "previewWithdraw(uint256)(uint256)"]
def previewWithdraw (assets : U256) : Query U256 := sharesOfUp assets

@[external "previewRedeem(uint256)(uint256)"]
def previewRedeem (shares : U256) : Query U256 := assetsOf shares

@[external "maxDeposit(address)(uint256)"]
def maxDeposit (_to : Address) : View U256 := pure U256.max

@[external "maxMint(address)(uint256)"]
def maxMint (_to : Address) : View U256 := pure U256.max

def sharesHeld (owner : Address) : Query U256 := do
  let slot ← balanceSlot owner
  View.readSlot slot

@[external "maxWithdraw(address)(uint256)"]
def maxWithdraw (owner : Address) : Query U256 := do
  let held ← sharesHeld owner
  assetsOf held

@[external "maxRedeem(address)(uint256)"]
def maxRedeem (owner : Address) : Query U256 := sharesHeld owner

@[external "deposit(uint256,address)(uint256)"]
def deposit (assets : U256) (to : Address) : Tx U256 := do
  let shares ← sharesOf assets
  enter to assets shares
  return shares

@[external "mint(uint256,address)(uint256)"]
def mint (shares : U256) (to : Address) : Tx U256 := do
  let assets ← assetsOfUp shares
  enter to assets shares
  return assets

@[external "withdraw(uint256,address,address)(uint256)"]
def withdraw (assets : U256) (to owner : Address) : Tx U256 := do
  let held ← sharesHeld owner
  let most ← assetsOf held
  Core.req (assets ≤ most) WithdrawMoreThanMax
  let shares ← sharesOfUp assets
  leave to owner assets shares
  return shares

@[external "redeem(uint256,address,address)(uint256)"]
def redeem (shares : U256) (to owner : Address) : Tx U256 := do
  let held ← sharesHeld owner
  Core.req (shares ≤ held) RedeemMoreThanMax
  let assets ← assetsOf shares
  leave to owner assets shares
  return assets

end Vault4626

open Vault4626

-- The table has 28 methods.
set_option maxRecDepth 65536 in
tx_dispatch dispatch [
  name, symbol, decimals, totalSupply, balanceOf, allowance, approve, transfer, transferFrom,
  nonces, permit, separator, assetOf, totalAssets, convertToShares, convertToAssets,
  previewDeposit, previewMint, previewWithdraw, previewRedeem, maxDeposit, maxMint, maxWithdraw,
  maxRedeem, deposit, mint, withdraw, redeem]

def construct (asset : Address) : Tx (List Nat) := tarn_do
  return Config.words asset

tx_constructor create := construct
