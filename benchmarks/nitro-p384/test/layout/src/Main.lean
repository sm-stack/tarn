-- SPDX-License-Identifier: MIT
import Adder.Prelude
import Adder.Precompiles
open Adder.Surface
open scoped Adder.Surface.WordOps
set_option adder.closedFrames true

-- Keep guards on both sides of scratch allocation in a fallible frame.
def checkedWords [ChainCtx] (x : Nat) : May Nat := do
  require! x != 0, stringPayload "zero"
  let words := #[64, 64, 64, 0, x, 0, 2, 0, 17]
  let hi ← Adder.Precompiles.limb Adder.oracleCall .modexp words 1
  let cubes := #[64, 64, 64, 0, x, 0, 3, 0, 17]
  let lo ← Adder.Precompiles.limb Adder.oracleCall .modexp cubes 2
  require! hi == 0, stringPayload "high"
  return lo

-- The loop uses the local layout. Its caller receives an extended heap.
def makeTable (x : Nat) : Array Nat := Id.run do
  let mut table := Array.replicate 4 0
  for i in [:4] do
    table := table.set! i (x + i)
  return table

def readTable (x : Nat) : May Nat := do
  require! x < 17, stringPayload "range"
  let t := makeTable x
  require! t[0]! == x, stringPayload "entry"
  return t[3]!

@[abi "checkLayout(uint256)(uint256)"]
def checkLayout [ChainCtx] (x : Nat) : May Nat := do
  let r ← checkedWords x
  readTable r
