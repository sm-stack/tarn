/- An ERC-20 token with an owner who can mint. It answers every call as
   OpenZeppelin's ERC20 v5 with Ownable does, the custom errors of ERC-6093 and
   the order of the checks among them. There are two differences: the owner is
   fixed at deployment, and a mint or a transfer checks each sum where
   OpenZeppelin argues that none can overflow.

   What is proved of this file is in Spec.lean, and README.md compares its gas
   with OpenZeppelin, Solmate and Solady. -/
import Tarn.Tx.Dispatch
import Tarn.Tx.Constructor

open Tarn hiding dispatch
open Tarn.Tx

immutables! Config { owner : Address }

-- In the order of OpenZeppelin's ERC20.
storage! Token {
  balances : Mapping Address U256,
  allowances : Mapping Address (Mapping Address U256),
  supply : U256
}

event! Transfer (indexed from : Address) (indexed to : Address) (value : U256)
event! Approval (indexed owner : Address) (indexed spender : Address) (value : U256)

error! ERC20InvalidSender (sender : Address)
error! ERC20InvalidReceiver (receiver : Address)
error! ERC20InsufficientBalance (sender : Address) (balance : U256) (needed : U256)
error! ERC20InvalidApprover (approver : Address)
error! ERC20InvalidSpender (spender : Address)
error! ERC20InsufficientAllowance (spender : Address) (allowance : U256) (needed : U256)
error! OwnableUnauthorizedAccount (account : Address)

/-- An allowance that a transfer does not use up. -/
def INFINITE : U256 := U256.max

/-! ### What anyone can read -/

@[external "name()(string)"]
def name : View (List Nat) := tarn_do
  return abiString! "Benchmark Token"

@[external "symbol()(string)"]
def symbol : View (List Nat) := tarn_do
  return abiString! "BENCH"

@[external "decimals()(uint8)"]
def decimals : View (List Nat) := tarn_do
  return [18]

@[external "owner()(address)"]
def ownerOf : View (List Nat) := tarn_do
  let owner ← Config.owner
  return [owner.val]

@[external "totalSupply()(uint256)"]
def totalSupply : View U256 := Token.supply.get

@[external "balanceOf(address)(uint256)"]
def balanceOf (account : Address) : View U256 := Token.balances.get account

@[external "allowance(address,address)(uint256)"]
def allowance (owner spender : Address) : View U256 := Token.allowances.get owner spender

/-! ### Transfers -/

/-- The receiver's balance is read after the sender's is written, so that a
    transfer to oneself leaves the balance as it was. -/
def move (src dst : Address) (amount : U256) : Tx Unit := tarn_do
  Core.req (src ≠ 0) (ERC20InvalidSender 0)
  Core.req (dst ≠ 0) (ERC20InvalidReceiver 0)
  let balance ← Token.balances.get src
  Core.req (amount ≤ balance) (ERC20InsufficientBalance src balance amount)
  let less ← balance - amount
  Token.balances.set src less
  let old ← Token.balances.get dst
  let more ← old + amount
  Token.balances.set dst more
  Transfer.emit src dst amount

@[external "transfer(address,uint256)(bool)"]
def transfer (dst : Address) (amount : U256) : Tx (List Nat) := tarn_do
  let sender ← caller
  move (Address.ofWord sender) dst amount
  return [1]

@[external "approve(address,uint256)(bool)"]
def approve (spender : Address) (amount : U256) : Tx (List Nat) := tarn_do
  let sender ← caller
  Core.req (Address.ofWord sender ≠ 0) (ERC20InvalidApprover 0)
  Core.req (spender ≠ 0) (ERC20InvalidSpender 0)
  Token.allowances.set (Address.ofWord sender) spender amount
  Approval.emit (Address.ofWord sender) spender amount
  return [1]

@[external "transferFrom(address,address,uint256)(bool)"]
def transferFrom (src dst : Address) (amount : U256) : Tx (List Nat) := tarn_do
  let sender ← caller
  let spender := Address.ofWord sender
  let limit ← Token.allowances.get src spender
  if limit ≠ INFINITE then
    Core.req (amount ≤ limit) (ERC20InsufficientAllowance spender limit amount)
    Core.req (src ≠ 0) (ERC20InvalidApprover 0)
    Core.req (spender ≠ 0) (ERC20InvalidSpender 0)
    let left ← limit - amount
    Token.allowances.set src spender left
  move src dst amount
  return [1]

/-! ### The owner -/

/-- New tokens for `dst`, by the constructor and by `mint`. -/
def issue (dst : Address) (amount : U256) : Tx Unit := tarn_do
  Core.req (dst ≠ 0) (ERC20InvalidReceiver 0)
  let supply ← Token.supply.get
  let more ← supply + amount
  Token.supply.set more
  let old ← Token.balances.get dst
  let new ← old + amount
  Token.balances.set dst new
  Transfer.emit 0 dst amount

@[external "mint(address,uint256)()"]
def mint (dst : Address) (amount : U256) : Tx (List Nat) := tarn_do
  let sender ← caller
  let owner ← Config.owner
  Core.req (Address.ofWord sender = owner) (OwnableUnauthorizedAccount (Address.ofWord sender))
  issue dst amount
  return []

tx_dispatch dispatch [transfer, transferFrom, approve, mint, balanceOf, allowance, totalSupply,
  name, symbol, decimals, ownerOf]

def construct (owner : Address) (amount : U256) : Tx (List Nat) := tarn_do
  issue owner amount
  return Config.words owner

tx_constructor create := construct
