/- Exercise the reader equations for lifted word buffers. The equations
   are kernel checked against the original surface programs. -/
import Tarn
import Tarn.Tx.Generate

open Tarn.Surface
open scoped Tarn.Surface.WordOps

def pairedTablesBody : Pure (List Nat) := Pure.withCall <| tarn_do
  unchecked do
    let mut xs := Array.replicate 8 (0 : Nat)
    xs[0] := 1
    let mut ys := Array.replicate 12 (0 : Nat)
    ys[0] := 2
    let mut total := 0
    for i in [0:8] do
      let v ← Pure.keccakNat [loadWord (32*i)]
      let w := keccakPacked [(v,0,32)]
      xs[i] := w
      ys[i+1] := w + 1
      total := total + w
    return [xs[5],ys[5],total]
def pairedTables : Tx (List Nat) := Tarn.Tx.View.toTx (liftM pairedTablesBody)
plain_kernel pairedTables
/-- info: 'pairedTables.stdCore' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms pairedTables.stdCore

-- The loop count reads a live array before the first iteration.
def tableTripCountBody : Pure (List Nat) := Pure.withCall <| tarn_do
  unchecked do
    let mut s := Array.replicate 18 (0 : Nat)
    for j in [0:6] do
      s[j] := loadWord (32*j)
    let mut a := 0
    for i in [0:(s[4] &&& 15)] do
      a := a + s[i]
    return [a]
def tableTripCount : Tx (List Nat) := Tarn.Tx.View.toTx (liftM tableTripCountBody)
plain_kernel tableTripCount
/-- info: 'tableTripCount.stdCore' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms tableTripCount.stdCore

def prefixSliceBody : Pure (List Nat) := Pure.withCall <| tarn_do
  unchecked do
    let h := loadWord 0
    let mut s ← Pure.keccakPrefixSlice h ⟨32,8⟩
    for _ in [0:3] do
      s ← Pure.keccakNat [s]
    return [s]
def prefixSlice : Tx (List Nat) := Tarn.Tx.View.toTx (liftM prefixSliceBody)
plain_kernel prefixSlice
/-- info: 'prefixSlice.stdCore' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms prefixSlice.stdCore

-- This exceeds the seven-part scalar hash limit.
def prefixWindowBody : Pure (List Nat) := Pure.withCall <| tarn_do
  unchecked do
    let mut xs := Array.replicate 45 (0 : Nat)
    for i in [0:45] do
      xs[i] := loadWord (32*i)
    let h ← Pure.keccakPrefixRange [(xs[0], 12, 20)] xs 1 44 0 32
    let mut s := h
    for _ in [0:3] do
      s ← Pure.keccakNat [s]
    return [s]
def prefixWindow : Tx (List Nat) := Tarn.Tx.View.toTx (liftM prefixWindowBody)
plain_kernel prefixWindow
/-- info: 'prefixWindow.stdCore' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms prefixWindow.stdCore

def boundedArrayBody : Pure (List Nat) := Pure.withCall <| tarn_do
  unchecked do
    let mut xs := Array.replicate 8 (0 : Nat)
    for i in [0:8] do
      xs[i] := loadWord (32*i)
    let h ← Pure.keccakArray xs 0 ((loadWord 4) &&& 7) 32
    let mut s := h
    for _ in [0:3] do
      s ← Pure.keccakNat [s]
    return [s]
def boundedArray : Tx (List Nat) := Tarn.Tx.View.toTx (liftM boundedArrayBody)
plain_kernel boundedArray
/-- info: 'boundedArray.stdCore' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms boundedArray.stdCore

-- Both a repeated read and an index captured before a write have to
-- refer to the original contents, even through nested scalar turns.
def capturedBody : Pure (List Nat) := Pure.withCall <| tarn_do
  unchecked do
    let mut t := Array.replicate 24 (0 : Nat)
    for i in [0:24] do
      t[i] := loadWord (32*i)
    let mut total := t[1]
    for i in [0:6] do
      total := t[1] + total + t[i]
    for i in [0:8] do
      let old := t[i]
      t[i] := total
      let mut n := 0
      for j in [0:4] do
        n := n + t[j] + old
      t[8+i] := n
    return [t[9],total]

def captured : Tx (List Nat) := Tarn.Tx.View.toTx (liftM capturedBody)
plain_kernel captured
/-- info: 'captured.stdCore' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms captured.stdCore

-- The inner scalar loop returns to the same surrounding continuation.
-- The later table loop still has to distinguish a captured read from the
-- current iteration's read, even when the index has the same expression.
def nestedScalarBody : Pure (List Nat) := Pure.withCall <| tarn_do
  unchecked do
    let mut a := Array.replicate 8 (0 : Nat)
    for i in [0:8] do
      a[i] := loadWord (32*i)
    let mut count := 0
    for i in [0:4] do
      let mut sum := a[i]
      for j in [0:4] do
        sum := sum + a[j]
      count := count + sum
    for i in [0:4] do
      let old := a[i]
      let mut sum := count
      for j in [0:4] do
        sum := sum + a[j] + old
      a[i] := sum
    return [count,a[2]]

def nestedScalar : Tx (List Nat) := Tarn.Tx.View.toTx (liftM nestedScalarBody)
plain_kernel nestedScalar
/-- info: 'nestedScalar.stdCore' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms nestedScalar.stdCore

-- The initial scalar loop state reads through a write to another lane.
def initialLaneBody : Pure (List Nat) := Pure.withCall <| tarn_do
  unchecked do
    let mut a := Array.replicate 4 (0 : Nat)
    a[0] := loadWord 0
    a[1] := loadWord 32
    let mut s := a[0]
    for i in [0:4] do
      s := s + i
    return [s]

def initialLane : Tx (List Nat) := Tarn.Tx.View.toTx (liftM initialLaneBody)
plain_kernel initialLane
/-- info: 'initialLane.stdCore' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms initialLane.stdCore

-- A selection still denotes a word even when it is outside the loop.
example : Tarn.Tx.DAG.wordy (.ite 0 1 2) = true := by decide
example : Tarn.Tx.DAG.wordy (.avar 0) = false := by decide

-- An unreachable constant table read must not become a ROM dependency.
def selectedIndex (n i : Nat) : Nat :=
  let order : Array Nat := #[2, 1, 0, 3]
  Tarn.choose (Tarn.weq n 4) order[i]! i

def selectedBody : Pure (List Nat) := Pure.withCall <| tarn_do
  unchecked do
    let mut a := Array.replicate 4 (0 : Nat)
    for i in [0:4] do
      a[i] := loadWord (32*i)
    let mut total := 0
    for i in [0:3] do
      total := total + a[selectedIndex 3 i]
    return [total]

def selected : Tx (List Nat) := Tarn.Tx.View.toTx (liftM selectedBody)
plain_kernel selected
/-- info: 'selected.stdCore' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms selected.stdCore
#guard (Tarn.Tx.DAG.lowerMany selected.ap).toOption.any fun (_,g) =>
  g.nodes.all fun line => !line.startsWith "effect Data("

-- A scalar loop reads an initialized region before the region becomes
-- part of another loop's state.
buffer! Pair [first : 1, rest : 3]

def freshReadsBody : Pure (List Nat) := Pure.withCall <| tarn_do
  unchecked do
    let mut layer := Pair.zeros
    layer[Pair.first] := loadWord 0
    layer[Pair.rest 0] := loadWord 32
    let mut total := 0
    for i in [0:2] do
      total := total + layer[i]
    layer[Pair.rest 1] := total
    for i in [0:2] do
      layer[i] := layer[i] + total
    return [layer[Pair.first]]

def freshReads : Tx (List Nat) := Tarn.Tx.View.toTx (liftM freshReadsBody)
plain_kernel freshReads
/-- info: 'freshReads.stdCore' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms freshReads.stdCore

-- Removing a dead number renumbers the test and both alternatives.
-- Interchanging the alternatives invalidates the same certificate.
open Tarn.Tx.DAG in
#guard Id.run do
  let a : Entry := ⟨[.num 99, .word 0, .word 32, .word 64, .ite 1 2 3, .wvar 5], .finish [4]⟩
  let .ok r := Tidying.find a | return false
  let swapped : Entry := ⟨[.word 0, .word 32, .word 64, .ite 0 2 1, .wvar 4], .finish [3]⟩
  return r.entry.nodes == [.word 0, .word 32, .word 64, .ite 0 1 2, .wvar 4] &&
    !tidyOk a.fuse swapped r.tidy

-- A write before opening the child changes the suspended parent's bytes.
def parentLaneBody : Pure (List Nat) := Pure.withCall <| tarn_do
  unchecked do
    let mut a := Array.replicate 8 (0 : Nat)
    for j in [0:8] do
      a[j] := loadWord (32*j)
    a[1] := loadWord 256
    let mut b := Array.replicate 4 (0 : Nat)
    b[0] := a[1]
    for i in [0:3] do
      b[i+1] := a[2*i] + a[2*i+1]
    return [b[1],a[1]]

def parentLane : Tx (List Nat) := Tarn.Tx.View.toTx (liftM parentLaneBody)
plain_kernel parentLane
/-- info: 'parentLane.stdCore' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms parentLane.stdCore

-- A constant LT remains an ordered guard even when the stack holds
-- the result as a literal. Check both outcomes and both node indices.
open Tarn.Tx.DAG in
#guard Id.run do
  let c := bare [.num 8, .num (2^64), .op .lt [0,1], .op .lt [1,0], .op .lt [0,5], .num 9]
  return foldedWord c [.lit 1] 2 && foldedWord c [.lit 0] 3 &&
    !foldedWord c [.lit 0] 2 && !foldedWord c [.lit 2] 2 && !foldedWord c [.lit 1] 4

-- A 32-byte prefix and an 8-byte slice give a literal length in the
-- checked stack. A different length or prefix location must fail.
open Tarn.Tx.DAG in
#guard Id.run do
  let g : Nodes := [.num 8,.num 32,.op .add [1,0],.wvar 3,.wvar 4]
  let w : Witness := ⟨g,[0,1,2,3,4],g,[],[],[]⟩
  let lead : Lead := ⟨none,[3]⟩
  let accepts (n off : Nat) :=
    let s : Tarn.Kernel.CState := ⟨0,[.lit 0,.lit n],[⟨.lit off,32,.is 3,0⟩]⟩
    Out.check g w [0x20] (atLit (lead.lies g w 32 2 2 s)) (fun _ => false) s (fun _ => true) (.hash 4)
  return accepts 40 0 && !accepts 39 0 && !accepts 40 1

/-- info: 'Tarn.Tx.DAG.Lead.lies_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Tarn.Tx.DAG.Lead.lies_ok

-- The loop stops at the lesser of a fixed limit and an array length.
-- Reversing the arms can select an unbounded word.
open Tarn.Tx.DAG in
#guard Id.run do
  let c := bare [.wvar 0,.num 21,.op .lt [1,0],.ite 2 1 0,.ite 2 0 1,.num 8,.ite 0 1 5]
  let capped := bounds c [] 2 3
  let reversed := bounds c [] 2 4
  let choice := bounds c [] 2 6
  return capped.hi == 21 && reversed.hi == Tarn.W-1 && choice.lo == 8 && choice.hi == 21

-- A constant selector chooses exactly one arm. The unused read has
-- no interval, even though its evaluation is sequenced before the choice.
open Tarn.Tx.DAG in
#guard Id.run do
  let c := bare [.wvar 0,.num 0,.num 7,.ite 1 0 2,.ite 2 2 0,.ite 1 2 0]
  let zero := bounds c [] 2 3
  let nonzero := bounds c [] 2 4
  return zero.lo == 7 && zero.hi == 7 && nonzero.lo == 7 && nonzero.hi == 7 &&
    (bounds c [] 2 5).hi == Tarn.W-1

-- An index permutation may set any bit present in either operand.
open Tarn.Tx.DAG in
#guard Id.run do
  let c := bare [.num 9,.num 2,.op .xor [0,1],.op .or [1,0],.wvar 4,.op .xor [0,4]]
  return (bounds c [] 2 2).hi == 15 && (bounds c [] 2 3).hi == 15 &&
    (bounds c [] 2 5).hi == Tarn.W-1

/-- info: 'Tarn.Tx.DAG.bounds_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Tarn.Tx.DAG.bounds_ok

-- A table freshly allocated inside a scalar loop still needs a known
-- length after its zero fill. Its first read observes the initial zero.
def nestedFillBody : Pure (List Nat) := Pure.withCall <| tarn_do
  unchecked do
    let mut total := 0
    for i in [0:12] do
      let mut row := Array.replicate 16 (0 : Nat)
      row[i] := loadWord (32*i)
      total := total + row[0] + row[i]
    return [total]

def nestedFill : Tx (List Nat) := Tarn.Tx.View.toTx (liftM nestedFillBody)
plain_kernel nestedFill
/-- info: 'nestedFill.stdCore' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms nestedFill.stdCore
open Tarn.Tx.DAG in
#guard (lowerMany nestedFill.ap).toOption.any fun (a,g) =>
  (draw a g []).toOption.any fun (b,h,_) =>
    (runtimeGraph b h).nodes.any (·.startsWith "effect ZeroWords ")

open Tarn.Tx.DAG in
#guard Id.run do
  let g := [.num 0,.wvar 1,.num 2,.wvar 3,.num 4]
  return kept g [3] [0,2,3,4] == [0,2] && kept g [3,1] [0,2,3,4] == [0] &&
    kept g [] [0,2,3,4] == [0,2,3,4] && (kept g [1] []).isEmpty

-- The table supplies m, the guard supplies k < m, and a fixed region
-- holds n words. A reverse read at m - 1 - k also needs m ≤ n.
open Tarn.Tx.DAG in
#guard Id.run do
  let g := [.wvar 0,.num 107,.op .lt [0,1],.wvar 3,.op .lt [3,0],
            .num 1,.op .sub [0,5],.op .sub [6,3],.num 432,.num 105]
  let facts := readFacts g (.data [10,12,18,26,74,106] 3) 0 []
  let c := bare g
  return facts == [2] && belowReverse c (4::facts) 7 8 &&
    !belowReverse c facts 7 8 && !belowReverse c (4::facts) 7 9 &&
    (readFacts g (.data [10,107] 3) 0 []).isEmpty &&
    (readFacts g (.data [10,12] 3) 3 []).isEmpty

/-- info: 'Tarn.Tx.DAG.belowReverse_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Tarn.Tx.DAG.belowReverse_ok

-- The optimizer must retain a dynamic ROM comparison inside a buffer,
-- even when no instruction consumes the comparison at runtime.
def indexedBody : Pure (List Nat) := Pure.withCall <| tarn_do
  unchecked do
    let mut a := Array.replicate 4 (0 : Nat)
    for i in [0:4] do
      a[i] := loadWord (32*i)
    let mut total := 0
    for i in [0:3] do
      total := total + a[selectedIndex 4 i]
    return [total]

def indexed : Tx (List Nat) := Tarn.Tx.View.toTx (liftM indexedBody)
plain_kernel indexed
open Tarn.Tx.DAG in
#guard (lowerMany indexed.ap).toOption.any fun (a,g) =>
  (draw a g []).toOption.any fun (b,h,_) =>
    (runtimeGraph b h).nodes.zipIdx.any fun (line,j) =>
      line.startsWith "effect Data(" && readFacts b.nodes (.data [2,1,0,3] 0) j [] == [j+2]

-- A previous turn supplies both a ROM selector and a read/write index.
def guardedBody : Pure (List Nat) := Pure.withCall <| tarn_do
  unchecked do
    let mut a := Array.replicate 8 (0 : Nat)
    a[0] := loadWord 0
    let mut val := 0
    for j in [0:4] do
      let order : Array Nat := #[2, 1, 0, 3]
      let i := a[j]
      let x := order[i >>> 1]!
      a[2*i] := x
      val := val + a[i+1]
    return [val,a[0]]
def guardedTest : Tx (List Nat) := Tarn.Tx.View.toTx (liftM guardedBody)
plain_kernel guardedTest
/-- info: 'guardedTest.stdCore' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms guardedTest.stdCore

open Tarn.Tx.DAG in
#guard Id.run do
  let c := bare [.wvar 0,.num 8,.op .mod [0,1],.num 0,.op .mod [0,3],.num 7]
  return belowMod c [] 2 1 && !belowMod c [] 2 5 && !belowMod c [] 4 3 &&
    !belowMod c [] 0 1 && !belowMod c [] 2 0

/-- info: 'Tarn.Tx.DAG.belowMod_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Tarn.Tx.DAG.belowMod_ok

-- A guarded read needs room for the entire table and a 32-byte copy.
private def guardedRead (last len : Nat) :=
  [0x80,0x60,last,0x10,0x5f,0x57,0x81,0x60,len,0x18,0x5f,0x57,0x60,20,0x01,0x5f,0x39,0x5f,0x51]
open Tarn.Tx.DAG in
#guard tableChecks (guardedRead 3 32) 0 4 == 12 && tableChecks (guardedRead 2 32) 0 4 == 0 &&
  tableChecks (guardedRead 3 31) 0 4 == 0 && dataStart (guardedRead 3 32) 0 &&
  dataStart ((guardedRead 3 32).drop 12) 0
/-- info: 'Tarn.Tx.DAG.tableChecks_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Tarn.Tx.DAG.tableChecks_ok

-- A scalar captured from a parent region before a child loop still
-- denotes the original read when the child returns its own frame.
def savedParentBody : Pure (List Nat) := Pure.withCall <| tarn_do
  unchecked do
    let mut p := Array.replicate 8 (0 : Nat)
    for j in [0:8] do p[j] := loadWord (32*j)
    let mut a := Array.replicate 4 (0 : Nat)
    for j in [0:4] do a[j] := p[j]
    let mut acc := 0
    for i in [0:8] do
      let x := p[i]
      let mut total := x
      for j in [0:4] do total := total + a[j]
      acc := acc + (total + x)
      for j in [0:4] do a[j] := total + a[j]
    return [acc,a[0]]
def savedParent : Tx (List Nat) := Tarn.Tx.View.toTx (liftM savedParentBody)
plain_kernel savedParent
/-- info: 'savedParent.stdCore' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms savedParent.stdCore

-- A literal equal to a cell address can also be a value read from the
-- same table. Moving the table to make room for spills moves only its addresses.
def shiftedTableBody : Pure (List Nat) := Pure.withCall <| tarn_do
  unchecked do
    let mut a := Array.replicate 8 (0 : Nat)
    a[0] := 128
    a[4] := loadWord 0
    for i in [0:4] do a[i] := a[4] + a[0] + i
    return [a[4],a[0]]

def shiftedTable : Tx (List Nat) := Tarn.Tx.View.toTx (liftM shiftedTableBody)
plain_kernel shiftedTable

open Tarn.Tx.DAG in
#guard Id.run do
  let some (a,g) := (lowerMany shiftedTable.ap).toOption | return false
  let some (_,m,none) := (draw a g [928]).toOption | return false
  let lines := m.nodes.toArray
  let addresses := lines.filterMap fun line => do
    let ["effect","Put",_,addr,_] := line.splitOn " " | none
    let some a := lines[← addr.toNat?]? | none
    if a.startsWith "U " then some a else none
  return addresses == #["U 3a0","U 420"] && lines.contains "U 80"

-- The helper sees the same updated table directly and through a
-- captured read of the stored loop result.
def sumCells (s : Array Nat) (x : Nat) : Pure Nat := tarn_do
  unchecked do
    let mut total := 0
    for j in [0:8] do
      total := total + s[j] * x
    return total

def sharedStoreBody : Pure (List Nat) := Pure.withCall <| tarn_do
  unchecked do
    let mut s := Array.replicate 40 (0 : Nat)
    for i in [0:8] do
      s[i] := loadWord (32*i)
    let mut x := loadWord 0
    let mut y := loadWord 32
    for _ in [0:8] do
      x := x * x
      y := y + x
    s[12] := y
    let z ← sumCells s s[12]
    return [z,s[12]]
def sharedStore : Tx (List Nat) := Tarn.Tx.View.toTx (liftM sharedStoreBody)
plain_kernel sharedStore
/-- info: 'sharedStore.stdCore' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms sharedStore.stdCore

open Tarn.Tx.DAG in
#guard Id.run do
  let some (a,g) := (lowerMany sharedStore.ap).toOption | return false
  let some (_,m,_) := (draw a g []).toOption | return false
  return (m.nodes.filter (·.startsWith "effect Put ")).length == 3
