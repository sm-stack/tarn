-- SPDX-License-Identifier: MIT
import Adder.Prelude
import Adder.Precompiles
set_option adder.coreOnly true
open Adder.Core hiding call
open Adder.Surface
open scoped Adder.Surface.WordOps
set_option adder.closedFrames true

-- Keep guards on both sides of scratch allocation in a fallible frame.
def checkedWords (x : Nat) : View Nat :=
  seq (m := View) (req (x != 0) (stringPayload "zero")) fun _ =>
  let words := #[64, 64, 64, 0, x, 0, 2, 0, 17]
  seq (m := View) (preArray .modexp words 0 9 1) fun result =>
  seq (m := View) (expect result []) fun hi =>
  let cubes := #[64, 64, 64, 0, x, 0, 3, 0, 17]
  seq (m := View) (preArray .modexp cubes 0 9 2) fun result =>
  seq (m := View) (expect result []) fun lo =>
  seq (m := View) (req (hi == 0) (stringPayload "high")) fun _ =>
  ret lo

-- The loop uses the local layout. Its caller receives an extended heap.
def makeTable (x : Nat) : View (Array Nat) := adder_do
  let mut table := Array.replicate 4 0
  for i in [0:4] do
    table[i] := Adder.wadd x i
  return table

def readTable (x : Nat) : View Nat :=
  seq (m := View) (req (x < 17) (stringPayload "range")) fun _ =>
  seq (makeTable x) fun t =>
  seq (m := View) (req (t[0]! == x) (stringPayload "entry")) fun _ =>
  ret t[3]!

@[abi "checkLayout(uint256)(uint256)"]
def checkLayout (x : Nat) : View Nat :=
  seq (checkedWords x) readTable
