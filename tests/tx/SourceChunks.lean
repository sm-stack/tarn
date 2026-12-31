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
