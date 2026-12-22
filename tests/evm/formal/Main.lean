/- What a contract can ask of the chain about accounts, gas and blobs, and
   its own end. The contract is made for the checker's rules and does
   nothing useful. -/
import Tarn.Tx.Dispatch

open Tarn hiding dispatch
open Tarn.Tx

storage! Probe { seen : U256, last : U256 }

/-- Balance, code size and code hash of an account. -/
@[external "account(address)(uint256,uint256,uint256)"]
def account (a : Address) : Query (List Nat) := tarn_do
  let b ← Query.balance a.val
  let n ← Query.codeSize a.val
  let h ← Query.codeHash a.val
  return [b, n, h]

/-- Three words of an account's code from a byte on, in another order, with
    a hash between the copy and the use. -/
@[external "code(address,uint256)(uint256,uint256,uint256,uint256)"]
def code (a : Address) (off : U256) : Query (List Nat) := tarn_do
  let w ← Query.codeWords a.val off.val 3
  let h ← Core.hashPacked [((w 0).val, 0, 32), ((w 2).val, 0, 32)]
  return [(w 2).val, (w 1).val, (w 0).val, h]

/-- Two copies of one word. Each asks again. -/
@[external "twice(address)(uint256,uint256)"]
def twice (a : Address) : Tx (List Nat) := tarn_do
  let x ← Tx.codeWords a.val 0 1
  Probe.last.set (x 0)
  let y ← Tx.codeWords a.val 0 1
  return [(x 0).val, (y 0).val]

@[external "blob(uint256)(uint256)"]
def blob (i : U256) : View (List Nat) := tarn_do
  let h ← View.blobhash i.val
  return [h]

/-- The gas before and after a store, which the store lies between. -/
@[external "meter(uint256)(uint256,uint256)"]
def meter (x : U256) : Tx (List Nat) := tarn_do
  let a ← Tx.gas
  Probe.seen.set x
  let b ← Tx.gas
  return [a, b]

/-- Leaves a mark and ends the contract. -/
@[external "close(address)()"]
def close (heir : Address) : Tx (List Nat) := tarn_do
  let n ← Probe.seen.get
  let next ← n + (1 : U256)
  Probe.seen.set next
  Tx.destroy heir.val

set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

tx_dispatch dispatch [account, code, twice, blob, meter, close]
