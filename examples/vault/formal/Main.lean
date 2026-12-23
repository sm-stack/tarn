/- A vault that holds one ERC-20 token for many depositors. A deposit makes
   shares and a redemption gives back the part of the assets that the shares
   stand for. The owner adds rewards with `distribute`, which raises what each
   share is worth, sets a cap and can pause deposits. Nobody can stop a
   redemption.

   Shares are records of this contract, not a token: there is no transfer or
   approval of them. The vault counts what it was told to pull, so a token
   that takes a fee on transfers or changes balances by itself does not fit.
   What is proved of this file is in Spec.lean. -/
import Tarn.Tx.Dispatch
import Tarn.Tx.Constructor

open Tarn hiding dispatch
open Tarn.Tx

/-! ### Storage, events and errors -/

-- Written into the code by the constructor, as `immutable` in Solidity.
immutables! Config { asset : Address, owner : Address }

-- Slots are numbered as Solidity does: `cap` and `paused` share slot 2.
storage! Vault {
  managed : U256,
  supply : U256,
  cap : U120, paused : Bool,
  shares : Mapping Address U256
}

event! Deposit (indexed sender : Address) (indexed receiver : Address) (assets : U256) (shares : U256)
event! Redeem (indexed holder : Address) (indexed receiver : Address) (assets : U256) (shares : U256)
event! Distributed (assets : U256)
event! CapSet (cap : U256)
event! PausedSet (paused : Bool)

error! NotOwner (caller : Address)
error! DepositsPaused
error! ReentrantCall
error! ZeroReceiver
error! ZeroAmount
error! NoShares
error! OverCap (assets : U256) (cap : U256)
error! NotEnoughShares (held : U256) (asked : U256)
error! TransferFailed (token : Address)

/-- A price that starts as if there were this many shares for one unit of the
    asset. Nobody can then make the first share so dear that the deposits of
    others round to nothing. -/
def OFFSET : U256 := 1000

/-! ### Guards -/

/-- The transient word that is 1 while the vault calls the token. -/
abbrev LOCK : Nat := 0

def whenOpen : Tx Unit := tarn_do
  let held ← tload LOCK
  Core.req (held = 0) ReentrantCall

def onlyOwner : Tx Unit := tarn_do
  let sender ← caller
  let owner ← Config.owner
  Core.req (Address.ofWord sender = owner) (NotOwner (Address.ofWord sender))

/-! ### Calls of the token -/

abbrev transfer_ : Nat := 0xa9059cbb
abbrev transferFrom_ : Nat := 0x23b872dd

/-- Calls the token and takes the replies that OpenZeppelin's SafeERC20 takes:
    the word 1, or no data from an account that has code. -/
def callAsset (selector : Nat) (args : List Nat) : Tx Unit := tarn_do
  let token ← Config.asset
  tstore LOCK 1
  let reply ← Tx.call token.val 0 (W - 1) (callData selector args)
  succeed reply
  let size ← replySize reply.2
  if size = 0 then
    let code ← codeSize token.val
    Core.req (0 < code) (TransferFailed token)
  else
    Core.req (32 ≤ size) (TransferFailed token)
    let word ← replyWord reply.2 0
    Core.req (word = 1) (TransferFailed token)
  tstore LOCK 0

/-! ### What anyone can read -/

@[external "asset()(address)"]
def assetOf : View (List Nat) := tarn_do
  let token ← Config.asset
  return [token.val]

@[external "owner()(address)"]
def ownerOf : View (List Nat) := tarn_do
  let owner ← Config.owner
  return [owner.val]

@[external "totalAssets()(uint256)"]
def totalAssets : View U256 := Vault.managed.get

@[external "totalShares()(uint256)"]
def totalShares : View U256 := Vault.supply.get

@[external "sharesOf(address)(uint256)"]
def sharesOf (holder : Address) : View U256 := Vault.shares.get holder

@[external "cap()(uint256)"]
def capOf : View U256 := Vault.cap.get

@[external "paused()(bool)"]
def pausedOf : View (List Nat) := tarn_do
  let paused ← Vault.paused.get
  return [paused.toNat]

/-! ### Depositors -/

/-- Pulls `assets` from the caller and gives the shares to `receiver`. -/
@[external "deposit(uint256,address)(uint256)"]
def deposit (assets : U256) (receiver : Address) : Tx U256 := tarn_do
  whenOpen
  let paused ← Vault.paused.get
  Core.req (!paused) DepositsPaused
  Core.req (receiver ≠ 0) ZeroReceiver
  -- Rounded down, so that a deposit never takes from those before it.
  let managed ← Vault.managed.get
  let supply ← Vault.supply.get
  let scaled ← assets * (← supply + OFFSET)
  let shares ← scaled / (← managed + (1 : U256))
  Core.req (0 < shares) ZeroAmount
  let newManaged ← managed + assets
  let cap ← Vault.cap.get
  Core.req (newManaged ≤ cap) (OverCap newManaged cap)
  -- Every write comes before the call of the token.
  Vault.managed.set newManaged
  let newSupply ← supply + shares
  Vault.supply.set newSupply
  let held ← Vault.shares.get receiver
  let newHeld ← held + shares
  Vault.shares.set receiver newHeld
  let sender ← caller
  let vault ← address
  callAsset transferFrom_ [sender, vault, assets.val]
  Deposit.emit (Address.ofWord sender) receiver assets shares
  return shares

/-- Burns `shares` of the caller and sends their assets to `receiver`. -/
@[external "redeem(uint256,address)(uint256)"]
def redeem (shares : U256) (receiver : Address) : Tx U256 := tarn_do
  whenOpen
  Core.req (receiver ≠ 0) ZeroReceiver
  let sender ← caller
  let held ← Vault.shares.get (Address.ofWord sender)
  Core.req (shares ≤ held) (NotEnoughShares held shares)
  -- Rounded down as well.
  let managed ← Vault.managed.get
  let supply ← Vault.supply.get
  let scaled ← shares * (← managed + (1 : U256))
  let assets ← scaled / (← supply + OFFSET)
  Core.req (0 < assets) ZeroAmount
  let newHeld ← held - shares
  Vault.shares.set (Address.ofWord sender) newHeld
  let newSupply ← supply - shares
  Vault.supply.set newSupply
  let newManaged ← managed - assets
  Vault.managed.set newManaged
  callAsset transfer_ [receiver.val, assets.val]
  Redeem.emit (Address.ofWord sender) receiver assets shares
  return assets

/-! ### The owner -/

/-- Pulls `assets` from the owner as a reward of all who hold shares. -/
@[external "distribute(uint256)()"]
def distribute (assets : U256) : Tx (List Nat) := tarn_do
  whenOpen
  onlyOwner
  let supply ← Vault.supply.get
  Core.req (0 < supply) NoShares
  let managed ← Vault.managed.get
  let newManaged ← managed + assets
  let cap ← Vault.cap.get
  Core.req (newManaged ≤ cap) (OverCap newManaged cap)
  Vault.managed.set newManaged
  let sender ← caller
  let vault ← address
  callAsset transferFrom_ [sender, vault, assets.val]
  Distributed.emit assets
  return []

/-- The most assets that deposits and rewards can reach. -/
@[external "setCap(uint256)()"]
def setCap (cap : U256) : Tx (List Nat) := tarn_do
  whenOpen
  onlyOwner
  Vault.cap.set cap
  CapSet.emit cap
  return []

/-- Stops deposits, or lets them go on. Redemptions do not look at it. -/
@[external "setPaused(bool)()"]
def setPaused (on : Bool) : Tx (List Nat) := tarn_do
  whenOpen
  onlyOwner
  Vault.paused.set on
  PausedSet.emit on
  return []

tx_dispatch dispatch [assetOf, ownerOf, totalAssets, totalShares, sharesOf, capOf, pausedOf,
  deposit, redeem, distribute, setCap, setPaused]

def construct (asset owner : Address) (cap : U256) : Tx (List Nat) := tarn_do
  Vault.cap.set cap
  return Config.words asset owner

tx_constructor create := construct
