import Tarn

namespace Test.Tx.PureLift

open Tarn.Surface

open Tarn.Surface.WordOps in
def scan (b : CallBytes) : Pure Bytes32 := tarn_do
  let mut cursor := b.off
  let mut sum := 0
  for _ in [0:b.len] do
    let v ← Pure.byteAt cursor
    if v == 0 then break
    let next := cursor + 1
    sum := sum + (if v == 1 && sum != 0 then next else v)
    cursor := next
  return ← Pure.keccakBytes b.off (cursor - b.off)

def plus (x y : U256) : Pure U256 := tarn_do
  let z ← x + y
  return z

-- A decoded argument initializes the first slot. A Nat shares its loop.
def untilClose (start count : U256) : Pure U256 := tarn_do
  let mut x := start
  let mut done := 0
  for _ in [0:count.val] do
    let y ← x / 2
    done := Tarn.choose (Tarn.wlt y.val 2) 1 0
    x := y
    if done != 0 then break
  require! done != 0
  return x

-- Two words and a validity flag use the same branch. The alternatives
-- have different arithmetic, and the check uses all three together.
open Tarn.Surface.WordOps in
def bounds (b : CallBytes) : Pure Bytes32 := tarn_do
  let tag ← Pure.byteAt b.off
  let x := if tag < 64 then tag + 1 else tag - 2
  let y := if tag < 64 then tag + 2 else tag - 1
  let ok := tag == 0 || (if tag < 64 then tag != 1 else tag != 255)
  require! x < y && y < b.len && ok
  return ← Pure.readScalar x (y - x)

-- Both arms rule out the same length. The equality test need not branch.
open Tarn.Surface.WordOps in
def picked (b : CallBytes) : Pure Bytes32 := tarn_do
  let v ← Pure.byteAt b.off
  let width := if v == 0 then 3 else 9
  let pos := if width == 5 then b.off + width else b.off
  return ← Pure.readScalar pos width

def echo (x : U256) : Tarn.Tx.View U256 := pure x

contract mixed [scan, plus, untilClose, bounds, picked, echo]

/-- info: 'Test.Tx.PureLift.mixed.stdCore' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms mixed.stdCore

end Test.Tx.PureLift
