/- An account whose code is followed by initcode and then by an immutable
   word. Until it is opened, only the operator that the constructor fixed may
   make a child. -/
import Tarn.Tx.Dispatch
import Tarn.Tx.Constructor

open Tarn hiding dispatch
open Tarn.Tx

immutables! Config { operator : Address }

storage! Made { count : U256, last : Address, opened : Bool }

/-- Initcode that stores the word after it in slot 0 and returns code that
    reads the slot. -/
def Child.code : List Nat :=
  [0x60,0x20,0x60,0x1a,0x5f,0x39, 0x5f,0x51,0x5f,0x55,
   0x67,0x5f,0x54,0x5f,0x52,0x60,0x20,0x5f,0xf3, 0x5f,0x52, 0x60,0x08,0x60,0x18,0xf3]

@[external "operator()(address)"]
def operator : Tx (List Nat) := tarn_do
  let a ← Config.operator
  return [a.val]

@[external "open(bool)()"]
def setOpen (on : Bool) : Tx (List Nat) := tarn_do
  let sender ← caller
  let owner ← Config.operator
  Core.req (¬ sender ≠ owner.val) []
  Made.opened.set on
  return []

@[external "make(uint256,uint256)(address,uint256)"]
def make (salt x : U256) : Tx (List Nat) := tarn_do
  let sender ← caller
  let owner ← Config.operator
  let opened ← Made.opened.get
  Core.req (opened || decide (sender = owner.val)) []
  Core.req (x.val ≠ 0) []
  let count ← Made.count.get
  let next ← count + (1 : U256)
  Made.count.set next
  let r ← Tx.create 0 (some salt.val) (embed Child.code [x.val])
  let a ← installed r
  Made.last.set (Address.ofWord a)
  return [a, next.val]

set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

tx_dispatch dispatch [operator, setOpen, make]

def construct (operator : Address) (start : U256) : Tx (List Nat) := tarn_do
  Made.count.set start
  return Config.words operator

tx_constructor create := construct
