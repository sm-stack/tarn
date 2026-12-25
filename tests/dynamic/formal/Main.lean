/- Arrays and bytes of any length, read from the calldata. The contract is
   made for the checker's rules and does nothing useful. -/
import Tarn.Tx.Dispatch

open Tarn hiding dispatch
open Tarn.Tx

/-- The sum of the storage words that the caller names. -/
@[external "total(bytes32[] slots)(uint256)"]
def total (slots : CallArray Bytes32) : Tx (List Nat) := tarn_do
  let mut sum : U256 := 0
  for i in [0:slots.len] do
    let slot ← slots.item i
    let x ← readSlot slot.val
    sum ← sum + x
  return [sum.val]

/-- The same word in each of them. -/
@[external "fill(bytes32[] slots, uint256 x)()"]
def fill (slots : CallArray Bytes32) (x : U256) : Tx (List Nat) := tarn_do
  for i in [0:slots.len] do
    let slot ← slots.item i
    sstore slot.val x.val
  return []

tx_dispatch dispatch [total, fill]
