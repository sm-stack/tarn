/- Repeated source calls should trigger module checkpoints even when a
   turn is tiny. Each continuation starts from the preceding theorem. -/
import Tarn

open Tarn.Surface Tarn.Surface.Pure
open scoped Tarn.Surface.WordOps

def sweep (a : Array Nat) (k : Nat) : Pure (Array Nat) := tarn_do
  unchecked do
    let mut a := a
    for i in [0:4] do a[i] := a[i]+k
    return a

def fourSweeps (a : Array Nat) (k : Nat) : Pure (Array Nat) := tarn_do
  unchecked do
    let a ← sweep a k
    let a ← sweep a (k+1)
    let a ← sweep a (k+2)
    sweep a (k+3)

def manyTurns : Pure (List Nat) := tarn_do
  unchecked do
    let mut seed := Array.replicate 4 0
    for i in [0:4] do seed[i] := (← Pure.loadWord (32*i))
    let a ← fourSweeps seed 0
    let a ← fourSweeps a 4
    let a ← fourSweeps a 8
    let a ← fourSweeps a 12
    let a ← fourSweeps a 16
    let a ← fourSweeps a 20
    let a ← fourSweeps a 24
    let a ← fourSweeps a 28
    return [a[0]]

def stagedEntry : Tx (List Nat) := Tarn.Tx.View.toTx (liftM manyTurns)
plain_kernel stagedEntry

open Lean in
run_cmd do
  let env ← getEnv
  unless env.contains `stagedEntry.checkpoint.scalars && !env.contains `stagedEntry.read do
    throwError "the reader did not pause between scalar and word lowering"

tx_continue stagedEntry
tx_continue stagedEntry
tx_continue stagedEntry
tx_continue stagedEntry
tx_continue stagedEntry
tx_actions stagedEntry
tx_turns stagedEntry
tx_link stagedEntry

/-- info: 'stagedEntry.stdCore' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms stagedEntry.stdCore
