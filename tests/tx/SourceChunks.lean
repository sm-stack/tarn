/- A lifted entry with no delayed scalar helpers still needs a checkpoint
   for its combined proof once it has more than eight array turns. -/
import Tarn

open Tarn.Surface Tarn.Surface.Pure
open scoped Tarn.Surface.WordOps

def chunks : Pure (List Nat) := tarn_do
  unchecked do
    let mut a := Array.replicate 8 0
    for i in [0:8] do a[i] := (← Pure.loadWord (32*i))
    for i in [0:8] do a[i] := a[i]+1
    for i in [0:8] do a[i] := a[i]+2
    for i in [0:8] do a[i] := a[i]+3
    for i in [0:8] do a[i] := a[i]+4
    for i in [0:8] do a[i] := a[i]+5
    for i in [0:8] do a[i] := a[i]+6
    for i in [0:8] do a[i] := a[i]+7
    for i in [0:8] do a[i] := a[i]+8
    return [a[0]]

def chunkEntry : Tx (List Nat) := Tarn.Tx.View.toTx (liftM chunks)
plain_kernel chunkEntry

open Lean in
run_cmd do
  let n := (← getEnv).constants.foldStage2 (fun n name c =>
    if c.isTheorem && name.toString.startsWith "chunkEntry.specialized.loop_" then n+1 else n) 0
  unless n > 9 do throwError "the combined equation was not split ({n} loop declarations)"

/-- info: 'chunkEntry.stdCore' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms chunkEntry.stdCore

-- Contextual reads on a branch of a loop stay on that branch. Either
-- carried value is a word, including the result of a dynamic choice.
def branching : Pure (List Nat) := Pure.withCall <| tarn_do
  unchecked do
    let mut x := Tarn.Surface.loadWord 0
    for i in [0:4] do
      if x == 0 then
        x := Tarn.choose i x (Tarn.Surface.loadWord 32)
      else
        x := Tarn.choose i (Tarn.Surface.loadWord 64) x
    return [x]

def branchingEntry : Tx (List Nat) := Tarn.Tx.View.toTx (liftM branching)
plain_kernel branchingEntry

/-- info: 'branchingEntry.stdCore' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms branchingEntry.stdCore

-- Early exits do not duplicate the suffix of a scalar loop.
def earlyExit : Pure (List Nat) := tarn_do
  unchecked do
    let mut x ← Pure.loadWord 0
    for i in [0:16] do
      if x == 0 then break
      x := x + (← Pure.loadWord (32*i))
    return [x]

def earlyEntry : Tx (List Nat) := Tarn.Tx.View.toTx (liftM earlyExit)
plain_kernel earlyEntry

/-- info: 'earlyEntry.stdCore' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms earlyEntry.stdCore

-- Each width has its own load and reversal proof.
def sliced : Pure (List Nat) := tarn_do
  unchecked do
    let x ← le32 0
    let y ← le64 4
    let z ← le128 12
    return [x,y,z]

def slicedEntry : Tx (List Nat) := Tarn.Tx.View.toTx (liftM sliced)
plain_kernel slicedEntry

/-- info: 'slicedEntry.stdCore' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms slicedEntry.stdCore

-- A literal mask on either side bounds the copy independently of calldata.
def masked : Pure (List Nat) := tarn_do
  unchecked do
    let x ← Pure.loadWord 0
    let y ← Pure.loadWord 32
    let a ← Pure.keccakBytes 28 (x &&& 511)
    let b ← Pure.keccakBytes 28 (511 &&& y)
    return [a.val,b.val]

def maskedEntry : Tx (List Nat) := Tarn.Tx.View.toTx (liftM masked)
plain_kernel maskedEntry

/-- info: 'maskedEntry.stdCore' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms maskedEntry.stdCore
