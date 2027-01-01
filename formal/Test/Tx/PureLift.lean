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

-- Decode a Nat table on a back edge, then read its new contents from
-- a second loop. The index and one of the carried types use aliases.
abbrev Index := Nat
abbrev Totals := Nat × Nat

open Tarn.Surface.WordOps in
def readTable (x : U256) : Pure Bool := tarn_do
  let mut table := Array.replicate 8 0
  let mut count := 0
  unchecked do
    table[0] := x.val
    for i in [0:7] do
      let prev : Index := table[i]
      table[i+1] := if prev = 0 then count + 1 else prev + count
      count := count + 1
    let mut total : Totals := (0, count)
    for i in [0:8] do
      total := (total.1 + table[i], total.2 + 1)
    return total.1 == total.2

open Tarn.Surface.WordOps in
def fixedTable (x : U256) : Pure Bool := tarn_do
  let table := #[0, x.val, 3, 4]
  let mut acc := 0
  unchecked do
    for i in [0:4] do
      acc := acc + table[i]
    return acc == 7

contract tables [readTable, fixedTable, echo]

/-- info: 'Test.Tx.PureLift.tables.stdCore' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms tables.stdCore

-- A lifted loop may write a computed choice before the reader groups
-- decisions. Both arms must fit the word stored in the array.
open Tarn.Surface.WordOps in
def storeChoice : Pure (List Nat) := tarn_do
  unchecked do
    let mut a := Array.replicate 4 0
    for i in [0:4] do
      let x ← Pure.loadWord (32 * i)
      let v := x + 1
      a[i] := if x != 0 then 7 - v else v
    let mut pos := 0
    for _ in [0:4] do
      if pos >= 4 then break
      pos := a[pos]
    return [pos, a[pos]]

def liftedChoice : Tx (List Nat) := Tarn.Tx.View.toTx (liftM storeChoice)
plain_kernel liftedChoice

/-- info: 'Test.Tx.PureLift.liftedChoice.stdCore' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms liftedChoice.stdCore

-- Only the last read can miss. The bound in the body ends at the exit.
#guard (Tarn.Tx.DAG.lowerMany liftedChoice.ap).toOption.any fun (_,g) =>
  (g.nodes.filter (·.startsWith "wmod ")).length == 1

-- The symbolic length has no word bound. The packed caller supplies
-- a u32, enough for the slice including its fixed prefix.
packedLayout! SliceHeader [
  len : u32, nonpayable, prefixBytes : bytes 8,
  slice message : len max < 65536, rest tail] <

open Tarn.Surface.WordOps in
def sliceBody (len off : Nat) : Pure (List Nat) := tarn_do
  unchecked do
    let mut a := Array.replicate 4 0
    for i in [0:4] do
      a[i] := 7
    let h ← Pure.keccakBytes off (Tarn.wadd 8 len)
    return [a[1], h.val]

def sliceCaller : Pure (List Nat) :=
  SliceHeader.parse fun h => sliceBody h.len h.prefixBytes

def liftedSlice : Tx (List Nat) := Tarn.Tx.View.toTx (liftM sliceCaller)
plain_kernel liftedSlice

/-- info: 'Test.Tx.PureLift.liftedSlice.stdCore' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms liftedSlice.stdCore

end Test.Tx.PureLift
