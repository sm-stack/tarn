/- Reuse one table through nested passes and a loop with an early exit.
   Both reads in each swap must see the table before either write. -/
import Tarn

open Tarn.Surface Tarn.Surface.Pure
open scoped Tarn.Surface.WordOps

private def swap (a : Array Nat) (i j : Nat) : Pure (Array Nat) := tarn_do
  let mut xs := a
  unchecked do
    let x := xs[i]
    let y := xs[j]
    xs[i] := y
    xs[j] := x
    return xs

def transform : Pure (List Nat) := tarn_do
  unchecked do
    let mut a := Array.replicate 32 0
    for i in [0:32] do
      a[i] := (← Pure.loadWord (Tarn.wmul 32 i))
    for _ in [0:2] do
      for j in [0:16] do
        a ← swap a j (j + 16)
    let mut total := 0
    for i in [0:32] do
      if total > 1000 then break
      total := total + a[i]
    return [total]

def direct : Tx (List Nat) := Tarn.Tx.View.toTx (liftM transform)
plain_kernel direct

/-- info: 'direct.stdCore' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms direct.stdCore

open Lean in
run_cmd do
  for name in (← getEnv).header.moduleNames do
    if name.components.take 2 == [`Tarn,`Gen] then throwError "legacy proof module {name}"

-- Two read-only tables sit above the one carried by the last loop.
-- Its lower bound is nonzero and the result reads the underlying table.
def depth : Pure (List Nat) := tarn_do
  unchecked do
    let mut a := Array.replicate 32 0
    let mut b := Array.replicate 32 0
    let mut c := Array.replicate 32 0
    for i in [0:32] do
      b[i] := (← Pure.loadWord (Tarn.wmul 32 i))
    for i in [0:32] do
      c[i] := (← Pure.loadWord (Tarn.wadd 32 (Tarn.wmul 32 i)))
    a[0] := b[0]
    for i in [1:32] do
      a[i] := b[i] + a[0] + c[i]
    return [a[31]]

def underlying : Tx (List Nat) := Tarn.Tx.View.toTx (liftM depth)
plain_kernel underlying
/-- info: 'underlying.stdCore' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms underlying.stdCore

-- A loop under a write to the middle table reads both its neighbours.
def middle : Pure (List Nat) := tarn_do
  unchecked do
    let mut a := Array.replicate 32 0
    let mut b := Array.replicate 32 0
    let mut c := Array.replicate 32 0
    for i in [0:32] do
      a[i] := (← Pure.loadWord (Tarn.wmul 32 i))
    -- Force b to be live below c before the scalar loop abstracts the
    -- region stack. The following write must preserve every lower slot.
    for i in [0:32] do
      b[i] := a[i] + 3
    for i in [0:32] do
      c[i] := (← Pure.loadWord (Tarn.wadd 32 (Tarn.wmul 32 i)))
    let mut start := 0
    for i in [0:32] do
      start := start + b[i]
    b[0] := start
    for i in [1:32] do
      let mut acc := 0
      for j in [0:8] do
        acc := acc + c[j] + a[j]
      b[i] := acc + b[0]
    let mut result := 0
    for i in [0:32] do
      result := result + b[i]
    return [result]

def nestedTables : Tx (List Nat) := Tarn.Tx.View.toTx (liftM middle)
plain_kernel nestedTables
/-- info: 'nestedTables.stdCore' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms nestedTables.stdCore

-- Consecutive writes before an inner loop must share the earlier environments.
def consecutive : Pure (List Nat) := tarn_do
  unchecked do
    let mut a := Array.replicate 32 0
    let mut n := 0
    for _ in [0:50] do
      for k in [0:24] do
        n := n + k
      a[0] := n + 0
      a[1] := n + 1
      a[2] := n + 2
      a[3] := n + 3
      a[4] := n + 4
      a[5] := n + 5
      a[6] := n + 6
      a[7] := n + 7
      a[8] := n + 8
      a[9] := n + 9
      a[10] := n + 10
      a[11] := n + 11
      a[12] := n + 12
      a[13] := n + 13
      a[14] := n + 14
      a[15] := n + 15
      a[16] := n + 16
      for j in [0:17] do
        n := n + a[j]
        if n == 99 then break
      if n == 200 then break
    return [n]

def manyWrites : Tx (List Nat) := Tarn.Tx.View.toTx (liftM consecutive)
plain_kernel manyWrites
/-- info: 'manyWrites.stdCore' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms manyWrites.stdCore
