/- Each way to make a contract, and what is read of the answer. The contract
   is made for the checker's rules and does nothing useful. -/
import Tarn.Tx.Dispatch

open Tarn hiding dispatch
open Tarn.Tx

storage! Maker { count : U256, last : Address }

/-- Initcode that stores the word after it in slot 0 and returns code that
    reads the slot. Every creation of `child` below runs these bytes. -/
def Child.code : List Nat :=
  [0x60,0x20,0x60,0x1a,0x5f,0x39, 0x5f,0x51,0x5f,0x55,
   0x67,0x5f,0x54,0x5f,0x52,0x60,0x20,0x5f,0xf3, 0x5f,0x52, 0x60,0x08,0x60,0x18,0xf3]

/-- Two words of the caller as initcode. A failure passes on its data. -/
@[external "plain(uint256,uint256)(address)", payable]
def plain (x y : U256) : Tx (List Nat) := tarn_do
  let value ← received
  let r ← Tx.create value.val none (wordsBytes [x.val, y.val])
  let a ← installed r
  Maker.last.set (Address.ofWord a)
  return [a]

/-- The count is written, the contract is made and the count is read again.
    The initcode may have called back. -/
@[external "salted(uint256,uint256)(address,uint256)"]
def salted (salt code : U256) : Tx (List Nat) := tarn_do
  let count ← Maker.count.get
  let next ← count + (1 : U256)
  Maker.count.set next
  let r ← Tx.create 0 (some salt.val) (wordsBytes [code.val])
  let a ← installed r
  let now ← Maker.count.get
  return [a, now.val]

/-- `Child.code` and its argument, at an address that the salt fixes. -/
@[external "child(uint256,uint256)(address)"]
def child (salt x : U256) : Tx (List Nat) := tarn_do
  let r ← Tx.create 0 (some salt.val) (embed Child.code [x.val])
  let a ← installed r
  return [a]

/-- One of each, and neither has to succeed. The second answer is an address
    or how much the initcode reverted with. -/
@[external "twins(uint256,uint256)(address,address,uint256)"]
def twins (salt x : U256) : Tx (List Nat) := tarn_do
  let r ← Tx.create 0 none (embed Child.code [x.val])
  let q ← Tx.create 0 (some salt.val) (embed Child.code [x.val])
  let n ← replySize q.2
  return [r.1, q.1, n]

/-- The calldata itself is the initcode. -/
@[payable]
def whole : Tx (List Nat) := tarn_do
  let value ← received
  let data ← Tx.calldata
  let r ← Tx.create value.val none data
  let a ← installed r
  return [a]

set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

tx_dispatch dispatch [plain, salted, child, twins] fallback whole
