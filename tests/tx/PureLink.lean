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
    if (`Tarn.Gen).isPrefixOf name then throwError "legacy proof module {name}"
