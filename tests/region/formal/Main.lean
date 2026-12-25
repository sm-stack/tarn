/- Pools that earn with time. Every method that moves one brings it up to
   date first: `accrue` reads the time, and where it has gone on it writes.
   With `opt = "size"` its steps are in the code once, as a region that each
   method enters with other words below on the stack. -/
import Tarn.Tx.Dispatch

open Tarn hiding dispatch
open Tarn.Tx

namespace Pools

storage! Book {
  rate : U256,
  stamp : Mapping U256 U256,
  total : Mapping U256 U256,
  cap : Mapping U256 U256,
  by_ : Mapping U256 Address,
  held : Mapping U256 (Mapping Address U256)
}

event! Accrued (indexed id : U256) (interest : U256)

abbrev WAD : U256 := 1000000000000000000

def clock (now : Nat) : U256 := ⟨wand now 0xffffffffffffffff,Nat.lt_of_le_of_lt Nat.and_le_right (by decide)⟩

/-- Add what pool `id` earned since the last call, and note the time and who
    asked. -/
def accrue (id : U256) (who : Address) : Tx Unit := tarn_do
  let now := clock (← timestamp)
  let stamp ← Book.stamp.get id
  if stamp ≠ now then
    let rate ← Book.rate.get
    let total ← Book.total.get id
    let time ← now - stamp
    let grown ← total * rate
    let part ← grown * time
    let interest ← part / WAD
    let sum ← total + interest
    Book.total.set id sum
    Book.stamp.set id now
    Book.by_.set id who
    Accrued.emit id interest

@[external "sync(uint256)"]
def sync (id : U256) : Tx Unit := tarn_do
  let who := Address.ofWord (← caller)
  accrue id who

@[external "save(uint256,uint256)"]
def save (id x : U256) : Tx Unit := tarn_do
  let who := Address.ofWord (← caller)
  accrue id who
  let held ← Book.held.get id who
  let more ← held + x
  Book.held.set id who more
  let total ← Book.total.get id
  let sum ← total + x
  Book.total.set id sum

/-- What was held before is on the stack while the pool earns. -/
@[external "take(uint256,uint256)(uint256)"]
def take (id x : U256) : Tx U256 := tarn_do
  let who := Address.ofWord (← caller)
  let held ← Book.held.get id who
  let left ← held - x
  accrue id who
  Book.held.set id who left
  let total ← Book.total.get id
  let sum ← total - x
  Book.total.set id sum
  return left

/-- The old cap is one more word there. -/
@[external "setCap(uint256,uint256)(uint256)"]
def setCap (id cap : U256) : Tx U256 := tarn_do
  let who := Address.ofWord (← caller)
  let old ← Book.cap.get id
  accrue id who
  Book.cap.set id cap
  return old

end Pools

open Pools

tx_dispatch dispatch [sync, save, take, setCap]
