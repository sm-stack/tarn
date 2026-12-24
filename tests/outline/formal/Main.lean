/- Savings that grow with time, so that every method that moves them begins
   with the same helper. Inlined, `accrue` and `pay` are in the code once for
   each method. With `opt = "size"` in Tarn.toml they are there once. -/
import Tarn.Tx.Dispatch

open Tarn hiding dispatch
open Tarn.Tx

namespace Savings

storage! Bank {
  total : U256, stamp : U256, rate : U256, paid : U256,
  held : Mapping Address U256
}

event! Accrued (interest : U256) (total : U256)
event! Moved (indexed who : Address) (amount : U256) (total : U256)

error! Refused (who : Address)
error! Early (stamp : U256)

abbrev WAD : U256 := 1000000000000000000

def clock (now : Nat) : U256 := ⟨wand now 0xffffffffffffffff,Nat.lt_of_le_of_lt Nat.and_le_right (by decide)⟩

/-- Add the interest since the last call, and note the time. -/
def accrue : Tx U256 := tarn_do
  let now := clock (← timestamp)
  let stamp ← Bank.stamp.get
  Core.req (decide (stamp.val ≤ now.val)) (Early stamp)
  let total ← Bank.total.get
  let rate ← Bank.rate.get
  let time ← now - stamp
  let grown ← total * rate
  let part ← grown * time
  let interest ← part / WAD
  let sum ← total + interest
  Bank.total.set sum
  Bank.stamp.set now
  let paid ← Bank.paid.get
  let more ← paid + interest
  Bank.paid.set more
  Accrued.emit interest sum
  return sum

/-- Ether to `who`, or a revert that names them. -/
def pay (who : Address) (amount : U256) : Tx Unit := tarn_do
  let r ← Tx.call who.val amount.val (W - 1) []
  Core.req r.1 (Refused who)

@[external "sync()(uint256)"]
def sync : Tx U256 := accrue

@[external "setRate(uint256)(uint256)"]
def setRate (rate : U256) : Tx U256 := tarn_do
  let total ← accrue
  Bank.rate.set rate
  return total

@[external "save()(uint256)", payable]
def save : Tx U256 := tarn_do
  let total ← accrue
  let who ← caller
  let amount ← received
  let held ← Bank.held.get (Address.ofWord who)
  let more ← held + amount
  Bank.held.set (Address.ofWord who) more
  let sum ← total + amount
  Bank.total.set sum
  Moved.emit (Address.ofWord who) more sum
  return more

@[external "take(uint256)(uint256)"]
def take (amount : U256) : Tx U256 := tarn_do
  let total ← accrue
  let who ← caller
  let held ← Bank.held.get (Address.ofWord who)
  let left ← held - amount
  Bank.held.set (Address.ofWord who) left
  let sum ← total - amount
  Bank.total.set sum
  pay (Address.ofWord who) amount
  Moved.emit (Address.ofWord who) left sum
  return left

/-- Two payments, one of them to another. -/
@[external "split(address,uint256,uint256)(uint256)"]
def split (dst : Address) (mine theirs : U256) : Tx U256 := tarn_do
  let total ← accrue
  let who ← caller
  let held ← Bank.held.get (Address.ofWord who)
  let amount ← mine + theirs
  let left ← held - amount
  Bank.held.set (Address.ofWord who) left
  let sum ← total - amount
  Bank.total.set sum
  pay (Address.ofWord who) mine
  pay dst theirs
  Moved.emit (Address.ofWord who) left sum
  return left

end Savings

open Savings

tx_dispatch dispatch [sync, setRate, save, take, split]
