/- A region beside a method with a loop. Four methods enter `touch`, and
   `spread` after its loop. No region goes into the loop, and the methods share
   theirs all the same. An entry with a loop gets a region only over the limit
   of its bytes, so the Makefile builds this one under a limit made up there. -/
import Tarn.Tx.Dispatch

open Tarn hiding dispatch
open Tarn.Tx

namespace Loops

storage! Book {
  stamp : Mapping U256 U256,
  by_ : Mapping U256 Address,
  total : Mapping U256 U256
}

event! Touched (indexed id : U256) (time : U256) (had : U256)

def clock (now : Nat) : U256 := ⟨wand now 0xffffffffffffffff,Nat.lt_of_le_of_lt Nat.and_le_right (by decide)⟩

/-- `had` is a word that the method has read or summed before. -/
def touch (id : U256) (who : Address) (had : U256) : Tx Unit := tarn_do
  let now := clock (← timestamp)
  let stamp ← Book.stamp.get id
  if stamp ≠ now then
    let time ← now - stamp
    Book.stamp.set id now
    Book.by_.set id who
    Touched.emit id time had

@[external "sync(uint256)"]
def sync (id : U256) : Tx Unit := tarn_do
  let total ← Book.total.get id
  touch id (Address.ofWord (← caller)) total

@[external "save(uint256,uint256)"]
def save (id x : U256) : Tx Unit := tarn_do
  let total ← Book.total.get id
  touch id (Address.ofWord (← caller)) total
  let sum ← total + x
  Book.total.set id sum

@[external "take(uint256,uint256)(uint256)"]
def take (id x : U256) : Tx U256 := tarn_do
  let total ← Book.total.get id
  let left ← total - x
  touch id (Address.ofWord (← caller)) total
  Book.total.set id left
  return left

@[external "spread(uint256,uint256[])(uint256)"]
def spread (id : U256) (from_ : CallArray U256) : Tx U256 := tarn_do
  let mut sum : U256 := 0
  for i in [0:from_.len] do
    let x ← Book.total.get (← from_.item i)
    let next ← sum + x
    sum := next
  touch id (Address.ofWord (← caller)) sum
  return sum

end Loops

open Loops

tx_dispatch dispatch [sync, save, take, spread]
