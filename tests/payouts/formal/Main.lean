/- Calls and creations inside loops and on one side of a condition. Each
   method is one held-out function of its own. -/
import Tarn.Tx.Dispatch

open Tarn hiding dispatch
open Tarn.Tx

storage! Book { paid : U256, missed : U256, last : Address }

event! Paid (indexed to : Address) (amount : U256)

/-- Initcode that stores the word after it in slot 0 and returns code that
    reads the slot. -/
def Child.code : List Nat :=
  [0x60,0x20,0x60,0x1a,0x5f,0x39, 0x5f,0x51,0x5f,0x55,
   0x67,0x5f,0x54,0x5f,0x52,0x60,0x20,0x5f,0xf3, 0x5f,0x52, 0x60,0x08,0x60,0x18,0xf3]

abbrev onPaid : Nat := 0x7ac3c02f

/-- One payment for each pair, in order. The first that fails takes back
    all of them and passes on its data. -/
@[external "payAll(address[],uint256[])(uint256)", payable]
def payAll (to : CallArray Address) (amounts : CallArray U256) : Tx U256 := tarn_do
  Core.req (decide (to.len = amounts.len)) []
  let mut total : U256 := 0
  for i in [0:to.len] do
    let dst ← to.item i
    let amount ← amounts.item i
    total ← total + amount
    let r ← Tx.call dst.val amount.val 50000 []
    succeed r
    Paid.emit dst amount
  let old ← Book.paid.get
  let new ← old + total
  Book.paid.set new
  return total

/-- A payee that asks for it is told of its payment. Whether it listened is
    counted and does not matter. -/
@[external "payOne(address,uint256,bool)(uint256)", payable]
def payOne (dst : Address) (amount : U256) (tell : Bool) : Tx U256 := tarn_do
  let r ← Tx.call dst.val amount.val 50000 []
  succeed r
  if tell then
    Tx.tryCall (Tx.call dst.val 0 50000 (callData onPaid [amount.val])) (fun _ => pure ()) fun _ => do
      let missed ← Book.missed.get
      let next ← missed + (1 : U256)
      Book.missed.set next
  let old ← Book.paid.get
  let new ← old + amount
  Book.paid.set new
  return new

/-- `count` children with the salts from `salt` on. -/
@[external "makeAll(uint256,uint256,uint256)(address)"]
def makeAll (count salt x : U256) : Tx (List Nat) := tarn_do
  let mut at_ : U256 := salt
  for _ in [0:count.val] do
    let r ← Tx.create 0 (some at_.val) (embed Child.code [x.val])
    let a ← installed r
    Book.last.set (Address.ofWord a)
    at_ ← at_ + (1 : U256)
  let last ← Book.last.get
  return [last.val]

set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

tx_dispatch dispatch [payAll, payOne, makeAll]
