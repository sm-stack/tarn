/- A locker of one token, made of the standard modules: an owner in a field of
   its own (`Ownable`), a lock around whatever calls the token
   (`ReentrancyGuard`), and calls of a token that may answer with nothing
   (`SafeERC20`). The locker declares the fields, the errors and the events,
   and lists every method that it has: the modules expose none. It counts what
   it was told to take, so a token that takes a fee is not for it. -/
import Tarn.Tx.Constructor
import Tarn.Tx.Std

open Tarn hiding dispatch
open Tarn.Tx Tarn.Tx.Std

-- The owner shares a slot with the flag.
storage! Locker {
  owner : Address, paused : Bool,
  token : Address,
  total : U256,
  credit : Mapping Address U256
}

event! OwnershipTransferred (indexed previousOwner : Address) (indexed newOwner : Address)

-- The modules' own errors, declared here so that they are in the ABI.
error! OwnableUnauthorizedAccount (account : Address)
error! OwnableInvalidOwner (owner : Address)
error! ReentrancyGuardReentrantCall
error! SafeERC20FailedOperation (token : Address)
error! Paused

/-- The transient word of the lock. -/
abbrev lock : Nat := 0

@[external "owner()(address)"]
def ownerOf : View (List Nat) := do
  let owner ← Locker.owner.get
  return [owner.val]

@[external "token()(address)"]
def tokenOf : View (List Nat) := do
  let token ← Locker.token.get
  return [token.val]

@[external "total()(uint256)"]
def total : View U256 := Locker.total.get

-- Halfway through a deposit or a withdrawal the answer would be stale.
@[external "credit(address)(uint256)"]
def credit (who : Address) : Tx U256 := do
  ReentrancyGuard.unlocked lock ReentrancyGuardReentrantCall
  Locker.credit.get who

@[external "transferOwnership(address)()"]
def transferOwnership (newOwner : Address) : Tx (List Nat) := do
  let old ← Ownable.transfer Locker.owner.field newOwner OwnableUnauthorizedAccount OwnableInvalidOwner
  OwnershipTransferred.emit old newOwner
  return []

@[external "setPaused(bool)()"]
def setPaused (on : Bool) : Tx (List Nat) := do
  Ownable.only Locker.owner.field OwnableUnauthorizedAccount
  Locker.paused.set on
  return []

@[external "deposit(uint256)()"]
def deposit (amount : U256) : Tx (List Nat) := do
  ReentrancyGuard.guarded lock (held := ReentrancyGuardReentrantCall) do
    let paused ← Locker.paused.get
    Core.req (!paused) Paused
    let sender := Address.ofWord (← caller)
    let self := Address.ofWord (← address)
    SafeERC20.transferFrom (← Locker.token.get) sender self amount SafeERC20FailedOperation
    let key ← Locker.credit sender.val
    (Locker.credit.field key).add amount
    Locker.total.field.add amount
  return []

-- The books are changed before the token is called.
@[external "withdraw(uint256)()"]
def withdraw (amount : U256) : Tx (List Nat) := do
  ReentrancyGuard.guarded lock (held := ReentrancyGuardReentrantCall) do
    let sender := Address.ofWord (← caller)
    let key ← Locker.credit sender.val
    (Locker.credit.field key).sub amount
    Locker.total.field.sub amount
    SafeERC20.transfer (← Locker.token.get) sender amount SafeERC20FailedOperation
  return []

tx_dispatch dispatch [ownerOf, tokenOf, total, credit, transferOwnership, setPaused, deposit, withdraw]

def construct (owner token : Address) : Tx (List Nat) := do
  Core.req (owner.val ≠ 0) (OwnableInvalidOwner owner)
  Locker.owner.set owner
  Locker.token.set token
  OwnershipTransferred.emit (Address.ofWord 0) owner
  return []

tx_constructor create := construct
