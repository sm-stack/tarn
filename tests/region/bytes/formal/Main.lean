/- A region beside methods that write bytes of any length. Three methods enter
   `touch`. The buffers of `digest`, `extSloads` and `zeros` stay in the caller.
   The last uses one CODECOPY. `extSloads` has a weight in
   Tarn.toml, so the build asks for it first. -/
import Tarn.Tx.Dispatch

open Tarn hiding dispatch
open Tarn.Tx

namespace Bytes

storage! Book {
  stamp : Mapping U256 U256,
  by_ : Mapping U256 Address,
  total : Mapping U256 U256
}

event! Touched (indexed id : U256) (time : U256)

def clock (now : Nat) : U256 := ⟨wand now 0xffffffffffffffff,Nat.lt_of_le_of_lt Nat.and_le_right (by decide)⟩

def touch (id : U256) (who : Address) : Tx Unit := tarn_do
  let now := clock (← timestamp)
  let stamp ← Book.stamp.get id
  if stamp ≠ now then
    let time ← now - stamp
    Book.stamp.set id now
    Book.by_.set id who
    Touched.emit id time

@[external "sync(uint256)"]
def sync (id : U256) : Tx Unit := tarn_do
  touch id (Address.ofWord (← caller))

@[external "save(uint256,uint256)"]
def save (id x : U256) : Tx Unit := tarn_do
  touch id (Address.ofWord (← caller))
  let total ← Book.total.get id
  let sum ← total + x
  Book.total.set id sum

@[external "take(uint256,uint256)(uint256)"]
def take (id x : U256) : Tx U256 := tarn_do
  let total ← Book.total.get id
  let left ← total - x
  touch id (Address.ofWord (← caller))
  Book.total.set id left
  return left

@[external "digest(bytes)(bytes32)"]
def digest (data : CallBytes) : Tx (List Nat) := tarn_do
  let h ← hashBytes (← data.bytes)
  return [h]

@[external "extSloads(bytes32[])(bytes32[])"]
def extSloads (slots : CallArray Bytes32) : Tx (List Nat) := tarn_do
  let mut out : List Nat := []
  for i in [0:slots.len] do
    let slot ← slots.item i
    let x ← readSlot slot.val
    out := out ++ [x.val]
  returnBytes (encoded [.ofWords out])

open Tarn.Surface in
@[external "zeros(uint256)(uint256[])"]
def zeros (n : U256) : Tx (List Nat) := tarn_do
  Core.req (decide (n.val < 2^16)) []
  let t : Array U256 := Array.replicate n.val 0
  returnBytes (encoded [.ofWords (t.toList.map (·.val))])

end Bytes

open Bytes

tx_dispatch dispatch [sync, save, take, digest, extSloads, zeros]
