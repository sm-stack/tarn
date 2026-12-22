/- An ether vault. `withdraw` sends with a CALL that forwards all gas and
   holds a transient lock meanwhile. Every other writer takes the lock's word
   first, so that whoever calls back changes nothing. The deposits add up to
   `total`. Ether that arrives by itself belongs to nobody.

   The contract is a module of its own, so that `bridges/ethlib` can import
   it beside the entry of another project. -/
import Tarn.Tx.Dispatch

namespace Safe
open Tarn hiding dispatch
open Tarn.Tx

/-- The transient word that is 1 while `withdraw` pays. -/
abbrev LOCK : Nat := 0

storage! Vault { total : U256, balances : Mapping Address U256 }

event! Deposited (indexed owner : Address) (amount : U256)
event! Withdrawn (indexed owner : Address) (amount : U256)

abbrev balanceOf_ : Nat := 0x70a08231

def credit : Tx U256 := tarn_do
  let held ← tload LOCK
  Core.req (held = 0) []
  let sender ← caller
  let amount ← received
  let old ← Vault.balances.get (Address.ofWord sender)
  let new ← old + amount
  Vault.balances.set (Address.ofWord sender) new
  let sum ← Vault.total.get
  let total ← sum + amount
  Vault.total.set total
  Deposited.emit (Address.ofWord sender) amount
  return new

tx_inline credit

/-- Returns the caller's balance after it. -/
@[external "deposit()(uint256)", payable]
def deposit : Tx U256 := credit

/-- Pays the caller and returns how many bytes it answered with. A payment
    that fails reverts with the callee's data. -/
@[external "withdraw(uint256)(uint256)"]
def withdraw (amount : U256) : Tx (List Nat) := tarn_do
  let held ← tload LOCK
  Core.req (held = 0) []
  tstore LOCK 1
  let sender ← caller
  let old ← Vault.balances.get (Address.ofWord sender)
  let new ← old - amount
  Vault.balances.set (Address.ofWord sender) new
  let sum ← Vault.total.get
  let total ← sum - amount
  Vault.total.set total
  let r ← Tx.call sender amount.val (W - 1) []
  succeed r
  let size ← replySize r.2
  tstore LOCK 0
  Withdrawn.emit (Address.ofWord sender) amount
  return [size]

@[external]
def total : View U256 := Vault.total.get

@[external "balanceOf(address)(uint256)"]
def balanceOf (who : Address) : View U256 := Vault.balances.get who

/-- The account's balance here and, by asking it, in another vault. -/
@[external "across(address,address)(uint256,uint256)"]
def across (other who : Address) : Query (List Nat) := tarn_do
  let size ← Query.codeSize other.val
  Core.req (0 < size) []
  let r ← Query.static other.val (W - 2) (callData balanceOf_ [who.val])
  Query.succeed r
  let n ← Query.replySize r.2
  Core.req (32 ≤ n) []
  let there ← Query.replyWord r.2 0
  let here ← Vault.balances.get who
  return [here.val, there.val]

def got : Tx Unit := tarn_do
  let _ ← credit

/-- A deposit by any other call that brings value. -/
@[payable]
def other : Tx Unit := tarn_do
  let value ← received
  Core.req (0 < value.val) []
  let _ ← credit

set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

tx_dispatch dispatch [deposit, withdraw, total, balanceOf, across] receive got fallback other

end Safe
