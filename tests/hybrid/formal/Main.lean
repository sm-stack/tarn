/- Points that members pass on, in a table of 18 methods with a `receive` and a
   `fallback`. Tarn.toml gives a weight to four, which are asked for first, and
   the others are found by halves. Among those are a method with a call and one
   with a loop, whose arms lie inside a leaf. Every leaf ends in the fallback,
   which branches and calls and is in the code once. -/
import Tarn.Tx.Dispatch

open Tarn hiding dispatch
open Tarn.Tx

storage! Points {
  owner : Address, total : U256, cap : U256, fee : U256,
  points : Mapping Address U256,
  allowed : Mapping Address (Mapping Address U256),
  handler : Address
}

event! Moved (indexed src : Address) (indexed dst : Address) (value : U256)

error! NotOwner (who : Address)
error! Short (held : U256) (asked : U256)

def onlyOwner : Tx Unit := tarn_do
  let sender ← caller
  let owner ← Points.owner.get
  Core.req (sender = owner.val) (NotOwner (Address.ofWord sender))

def take (who : Address) (value : U256) : Tx Unit := tarn_do
  let held ← Points.points.get who
  Core.req (value ≤ held) (Short held value)
  let left ← held - value
  Points.points.set who left

def give (who : Address) (value : U256) : Tx Unit := tarn_do
  let held ← Points.points.get who
  let new ← held + value
  Points.points.set who new

/-! ### With a weight -/

@[external "transfer(address,uint256)(bool)"]
def transfer (dst : Address) (value : U256) : Tx (List Nat) := tarn_do
  let sender ← caller
  take (Address.ofWord sender) value
  give dst value
  Moved.emit (Address.ofWord sender) dst value
  return [1]

@[external]
def balanceOf (who : Address) : View U256 := Points.points.get who

@[external "approve(address,uint256)(bool)"]
def approve (spender : Address) (value : U256) : Tx (List Nat) := tarn_do
  let sender ← caller
  Points.allowed.set (Address.ofWord sender) spender value
  return [1]

@[external "transferFrom(address,address,uint256)(bool)"]
def transferFrom (src dst : Address) (value : U256) : Tx (List Nat) := tarn_do
  let sender ← caller
  let may ← Points.allowed.get src (Address.ofWord sender)
  Core.req (value ≤ may) (Short may value)
  let left ← may - value
  Points.allowed.set src (Address.ofWord sender) left
  take src value
  give dst value
  Moved.emit src dst value
  return [1]

/-! ### Without one -/

@[external]
def allowance (who spender : Address) : View U256 := Points.allowed.get who spender

@[external "owner()(address)"]
def owner : View (List Nat) := tarn_do
  let who ← Points.owner.get
  return [who.val]

@[external]
def total : View U256 := Points.total.get

@[external]
def cap : View U256 := Points.cap.get

@[external]
def fee : View U256 := Points.fee.get

@[external "setOwner(address)(bool)"]
def setOwner (to : Address) : Tx (List Nat) := tarn_do
  onlyOwner
  Points.owner.set to
  return [1]

@[external "setCap(uint256)(uint256)"]
def setCap (value : U256) : Tx U256 := tarn_do
  onlyOwner
  let old ← Points.cap.get
  Points.cap.set value
  return old

@[external "setFee(uint256)(uint256)"]
def setFee (value : U256) : Tx U256 := tarn_do
  onlyOwner
  let old ← Points.fee.get
  Points.fee.set value
  return old

@[external "mint(address,uint256)(uint256)"]
def mint (dst : Address) (value : U256) : Tx U256 := tarn_do
  onlyOwner
  let total ← Points.total.get
  let cap ← Points.cap.get
  let new ← total + value
  Core.req (new ≤ cap) (Short cap new)
  Points.total.set new
  give dst value
  return new

@[external "burn(uint256)(uint256)"]
def burn (value : U256) : Tx U256 := tarn_do
  let sender ← caller
  take (Address.ofWord sender) value
  let total ← Points.total.get
  let new ← total - value
  Points.total.set new
  return new

@[external "deposit()(uint256)", payable]
def deposit : Tx U256 := tarn_do
  let sender ← caller
  let amount ← received
  give (Address.ofWord sender) amount
  return amount

@[external "cash(uint256)(uint256)"]
def cash (value : U256) : Tx U256 := tarn_do
  let sender ← caller
  take (Address.ofWord sender) value
  let r ← Tx.call sender value.val 50000 []
  succeed r
  return value

@[external "sum(uint256[])(uint256)"]
def sum (xs : CallArray U256) : Tx U256 := tarn_do
  let mut all : U256 := 0
  for i in [0:xs.len] do
    let x ← xs.item i
    all ← all + x
  return all

@[external "twice(uint256)(uint256)"]
def twice (x : U256) : Tx U256 := tarn_do
  let y ← x + x
  return y

def topUp : Tx (List Nat) := tarn_do
  let sender ← caller
  let amount ← received
  give (Address.ofWord sender) amount
  return []

/-- What no method takes goes to the handler, if there is one. -/
def handle : Tx (List Nat) := tarn_do
  let to ← Points.handler.get
  if to.val = 0 then return []
  let data ← Tx.calldata
  let r ← Tx.call to.val 0 (W - 2) data
  succeed r
  relay r.2

tx_dispatch dispatch [
  transfer, balanceOf, approve, transferFrom,
  allowance, owner, total, cap, fee, setOwner, setCap, setFee,
  mint, burn, deposit, cash, sum, twice] receive topUp fallback handle
