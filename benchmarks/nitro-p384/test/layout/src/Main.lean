-- SPDX-License-Identifier: MIT
import Tarn
open Tarn.Core hiding call
open Tarn.Surface
open scoped Tarn.Surface.WordOps

-- Keep guards on both sides of scratch allocation in a fallible call.
def checkedWords (x : Nat) : Pure Nat := tarn_do
  require! x != 0, stringPayload "zero"
  let words := #[64, 64, 64, 0, x, 0, 2, 0, 17]
  let some hi ← preArray .modexp words 0 9 1 | revert! []
  let cubes := #[64, 64, 64, 0, x, 0, 3, 0, 17]
  let some lo ← preArray .modexp cubes 0 9 2 | revert! []
  require! hi == 0, stringPayload "high"
  return lo

-- The loop uses the local layout. Its caller receives an extended heap.
def makeTable (x : Nat) : Pure (Array Nat) := tarn_do
  let mut table := Array.replicate 4 0
  for i in [0:4] do
    table[i] := Tarn.wadd x i
  return table

def readTable (x : Nat) : Pure Nat := tarn_do
  require! x < 17, stringPayload "range"
  let t ← makeTable x
  require! (← t[0]) == x, stringPayload "entry"
  return ← t[3]

def checkLayout (x : U256) : Tarn.Tx.View U256 := liftM (m := Tarn.Surface.Pure) <| tarn_do
  let y ← checkedWords x.val
  return Tarn.Word256.ofNat (← readTable y)

contract dispatch [checkLayout]
