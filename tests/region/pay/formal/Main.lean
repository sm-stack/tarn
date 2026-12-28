/- What a method knows of a word and needs again after a region. Each has the
   address of a callee, which the ABI has shown to be below 2^160, and calls it
   once `touch` is through. The call masks the address again. `tell` sends bytes
   on as well, whose length has no such mask: the test before the region says
   what the call has to know of it. -/
import Tarn.Tx.Dispatch

open Tarn hiding dispatch
open Tarn.Tx

namespace Pay

storage! Book {
  stamp : Mapping U256 U256,
  by_ : Mapping U256 Address,
  total : Mapping U256 U256
}

event! Touched (indexed id : U256) (time : U256)

interface! IHook {
  "moved(uint256,uint256)()" (id : U256) (x : U256) : Unit
  "told(uint256,bytes)()" (id : U256) (data : CallBytes) : Unit
}

def clock (now : Nat) : U256 := ⟨wand now 0xffffffffffffffff,Nat.lt_of_le_of_lt Nat.and_le_right (by decide)⟩

def touch (id : U256) (who : Address) : Tx Unit := tarn_do
  let now := clock (← timestamp)
  let stamp ← Book.stamp.get id
  if stamp ≠ now then
    let time ← now - stamp
    Book.stamp.set id now
    Book.by_.set id who
    Touched.emit id time

@[external "sync(uint256,address)"]
def sync (id : U256) (hook : Address) : Tx Unit := tarn_do
  touch id (Address.ofWord (← caller))
  IHook.moved hook id 0

@[external "save(uint256,uint256,address)"]
def save (id x : U256) (hook : Address) : Tx Unit := tarn_do
  touch id (Address.ofWord (← caller))
  let total ← Book.total.get id
  let sum ← total + x
  Book.total.set id sum
  IHook.moved hook id x

@[external "take(uint256,uint256,address)(uint256)"]
def take (id x : U256) (hook : Address) : Tx U256 := tarn_do
  let total ← Book.total.get id
  let left ← total - x
  touch id (Address.ofWord (← caller))
  Book.total.set id left
  IHook.moved hook id x
  return left

@[external "tell(uint256,address,bytes)"]
def tell (id : U256) (hook : Address) (data : CallBytes) : Tx Unit := tarn_do
  touch id (Address.ofWord (← caller))
  IHook.told hook id data

end Pay

open Pay

tx_dispatch dispatch [sync, save, take, tell]
