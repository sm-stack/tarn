/- A region in a table that is found by halves. The four methods that enter it
   are not beside each other in the order of the build, and it calls a contract
   on its way, so each arm of the table has fewer blocks than in the source,
   where every method has that call by itself. -/
import Tarn

open Tarn hiding dispatch
open Tarn.Tx

namespace Many

storage! Book {
  model : Address,
  stamp : Mapping U256 U256,
  total : Mapping U256 U256,
  cap : Mapping U256 U256,
  held : Mapping U256 (Mapping Address U256)
}

event! Accrued (indexed id : U256) (interest : U256)

interface! IModel {
  "rate(uint256,uint256)(uint256)" (id : U256) (total : U256) : U256
}

def clock (now : Nat) : U256 := ⟨wand now 0xffffffffffffffff,Nat.lt_of_le_of_lt Nat.and_le_right (by decide)⟩

/-- Add what pool `id` earned at the rate that the model says. -/
def accrue (id : U256) : Tx Unit := tarn_do
  let now := clock (← timestamp)
  let stamp ← Book.stamp.get id
  if stamp ≠ now then
    let model ← Book.model.get
    let total ← Book.total.get id
    let rate ← IModel.rate model id total
    let time ← now - stamp
    let interest ← rate * time
    let sum ← total + interest
    Book.total.set id sum
    Book.stamp.set id now
    Accrued.emit id interest

def sync (id : U256) : Tx Unit := accrue id

def model : View (List Nat) := tarn_do
  let who ← Book.model.get
  return [who.val]

def stamp (id : U256) : View U256 := Book.stamp.get id

def save (id x : U256) : Tx Unit := tarn_do
  let who := Address.ofWord (← caller)
  accrue id
  let held ← Book.held.get id who
  let more ← held + x
  Book.held.set id who more
  let total ← Book.total.get id
  let sum ← total + x
  Book.total.set id sum

def total (id : U256) : View U256 := Book.total.get id

def cap (id : U256) : View U256 := Book.cap.get id

def held (id : U256) (who : Address) : View U256 := Book.held.get id who

/-- What was held before is on the stack while the pool earns. -/
def take (id x : U256) : Tx U256 := tarn_do
  let who := Address.ofWord (← caller)
  let held ← Book.held.get id who
  let left ← held - x
  accrue id
  Book.held.set id who left
  let total ← Book.total.get id
  let sum ← total - x
  Book.total.set id sum
  return left

def setModel (to : Address) : Tx Unit := Book.model.set to

def double (x : U256) : Tx U256 := x + x

def less (x y : U256) : Tx U256 := x - y

def product (x y : U256) : Tx U256 := x * y

def setCap (id cap : U256) : Tx U256 := tarn_do
  let old ← Book.cap.get id
  accrue id
  Book.cap.set id cap
  return old

def half (x : U256) : Tx U256 := x / (2 : U256)

open Tarn.Surface in
/-- A caller can fill a buffer while other methods share a region. -/
def zeros (n : U256) : Tx (List Nat) := tarn_do
  Core.req (decide (n.val < 2^16)) []
  let t : Array U256 := Array.replicate n.val 0
  returnBytes (encoded [.ofWords (t.toList.map (·.val))])

end Many

open Many

contract dispatch [sync "sync(uint256)", model "model()(address)", stamp "stamp(uint256)(uint256)", save "save(uint256,uint256)", total "total(uint256)(uint256)", cap "cap(uint256)(uint256)", held "held(uint256,address)(uint256)", take "take(uint256,uint256)(uint256)", setModel "setModel(address)", double "double(uint256)(uint256)", less "less(uint256,uint256)(uint256)", product "product(uint256,uint256)(uint256)", setCap "setCap(uint256,uint256)(uint256)", half "half(uint256)(uint256)", zeros "zeros(uint256)(uint256[])"]
