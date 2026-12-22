/- Custom errors in every place a revert can stand: a condition, either
   side of an `if`, a turn of a loop and after a call that failed. -/
import Tarn.Tx.Dispatch

open Tarn hiding dispatch
open Tarn.Tx

storage! Safe { owner : Address, closed : Bool, total : U256, balances : Mapping Address U256 }

error! Closed
error! NotOwner (who : Address) (shut : Bool)
error! Short (held : U256) (asked : U256)
error! Over (value : U256) (limit : U256)
error! Refused (to : Address) (amount : U256)

@[external "close(bool)(bool)"]
def close (shut : Bool) : Tx (List Nat) := tarn_do
  let sender ← caller
  let owner ← Safe.owner.get
  if owner.val = sender then
    Safe.closed.set shut
    return [1]
  else
    throw (NotOwner (Address.ofWord sender) shut)

@[external "deposit()(uint256)", payable]
def deposit : Tx U256 := tarn_do
  let closed ← Safe.closed.get
  Core.req (!closed) Closed
  let sender ← caller
  let amount ← received
  let old ← Safe.balances.get (Address.ofWord sender)
  let new ← old + amount
  Safe.balances.set (Address.ofWord sender) new
  return new

/-- Two errors of different kinds, one after the other. -/
@[external "withdraw(uint256)(uint256)"]
def withdraw (amount : U256) : Tx U256 := tarn_do
  let closed ← Safe.closed.get
  Core.req (!closed) Closed
  let sender ← caller
  let old ← Safe.balances.get (Address.ofWord sender)
  Core.req (decide (amount.val ≤ old.val)) (Short old amount)
  let new ← old - amount
  Safe.balances.set (Address.ofWord sender) new
  let r ← Tx.call sender amount.val 50000 []
  Core.req r.1 (Refused (Address.ofWord sender) amount)
  return new

/-- `withdraw` with no data in any revert, to compare what success costs. -/
@[external "withdrawPlain(uint256)(uint256)"]
def withdrawPlain (amount : U256) : Tx U256 := tarn_do
  let closed ← Safe.closed.get
  Core.req (!closed) []
  let sender ← caller
  let old ← Safe.balances.get (Address.ofWord sender)
  Core.req (decide (amount.val ≤ old.val)) []
  let new ← old - amount
  Safe.balances.set (Address.ofWord sender) new
  let r ← Tx.call sender amount.val 50000 []
  Core.req r.1 []
  return new

/-- An error from inside a loop has the element of its turn. -/
@[external "sum(uint256[],uint256)(uint256)"]
def sum (xs : CallArray U256) (limit : U256) : Tx U256 := tarn_do
  let mut total : U256 := 0
  for i in [0:xs.len] do
    let x ← xs.item i
    Core.req (decide (x.val ≤ limit.val)) (Over x limit)
    total ← total + x
  Safe.total.set total
  return total

/-- Guards with the same data, and one between them with other data. The
    first that fails decides what the caller sees. -/
@[external "range(uint256,uint256,uint256)(uint256)"]
def range (low x high : U256) : Tx U256 := tarn_do
  Core.req (decide (low.val ≠ 0)) []
  Core.req (decide (x.val ≠ 0)) []
  Core.req (decide (low.val ≤ x.val)) (Short x low)
  Core.req (decide (high.val ≠ 0)) []
  Core.req (decide (x.val ≤ high.val)) (Short high x)
  return x

set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

tx_dispatch dispatch [close, deposit, withdraw, withdrawPlain, sum, range]
