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

def echo (x : U256) : Tarn.Tx.View U256 := pure x

contract mixed [scan, plus, untilClose, echo]

/-- info: 'Test.Tx.PureLift.mixed.stdCore' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms mixed.stdCore

end Test.Tx.PureLift
