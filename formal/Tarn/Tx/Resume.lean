/- Run the same generator in a data module, sibling checks and a join.
   Each check sees only data. The join uses the proofs by name and the
   kernel checks their types. The serial option remains for small fixtures. -/
import Lean

namespace Tarn.Tx.DAG.Resume
open Lean Elab Command

private def limit : CommandElabM Nat := return (← getOptions).get `tarn.checks 0
private def budget : CommandElabM Nat := return (← getOptions).get `tarn.shardWeight 0
private def shard : CommandElabM Nat := return (← getOptions).get `tarn.shard 0

def fanout : CommandElabM Bool := return (← budget) != 0
def partly : CommandElabM Bool := return (← fanout) || (← limit) != 0

/-- The cursor belongs to this invocation of tx_segments, including the
    commands issued by Regional. It is discarded when the command ends. -/
private def cursor : CommandElabM (Nat × Nat) := do
  let opts ← getOptions
  return (opts.get `tarn.currentShard 1,opts.get `tarn.usedWeight 0)

private def selectShard (weight : Nat) : CommandElabM Bool := do
  let (index,used) ← cursor
  let (i,w) := if used > 0 && used + weight > (← budget) then (index+1,weight) else (index,used+weight)
  modifyScope fun s => {s with opts := (s.opts.set `tarn.currentShard i).set `tarn.usedWeight w}
  return (← shard) == i

def stop {α : Type} (left := "the claim is for another module") : CommandElabM α :=
  throw (.error .missing (.tagged `tarn.checks left))

def upTo (x : CommandElabM Unit) : CommandElabM Unit := withScope id do
  try x catch
    | .error at_ m =>
      unless m.hasTag (· == `tarn.checks) do throw (.error at_ m)
      if ← fanout then
        if (← shard) == 0 then logInfo m!"Tx check shards {(← cursor).1}"
      else logInfo m
    | e => throw e

def missing (name : Name) : CommandElabM Bool := do
  let env ← getEnv
  let full := (← getCurrNamespace) ++ name
  if name == `bytecode && env.contains full && (env.getModuleIdxFor? full).isNone then
    throwError "this module has stated {full} already"
  return !env.contains full

private def made : CommandElabM Nat := do
  let space ← getCurrNamespace
  return (← getEnv).constants.foldStage2 (fun n name c => if c.isTheorem && space.isPrefixOf name then n+1 else n) 0

/-- Assign an independent check before executing it. Oversized checks have
    a shard of their own. Weight is in units of a short span. -/
def once (name : Name) (x : CommandElabM Unit) (weight := 1) : CommandElabM Unit := do
  unless ← missing name do return
  if ← fanout then
    unless ← selectShard (max 1 weight) do return
  else if (← limit) != 0 && (← limit) ≤ (← made) then stop "the rest is for another module"
  x

private def declares (c : Syntax) : Option Name :=
  if c[0].isToken "kernel_rfl" then some c[1].getId
  else (c.find? (·.isOfKind ``Parser.Command.declId)).map (·[0].getId)

def weighted (weight : Nat) (c : Syntax) : CommandElabM Unit := do
  match declares c with
  | some name =>
    if (c.find? (·.isToken "def")).isSome then
      if ← missing name then elabCommand c
    else once name (elabCommand c) weight
  | none => unless ← fanout do elabCommand c

def run (c : Syntax) : CommandElabM Unit := weighted 1 c

/-- Glue terms can mention sibling proofs, so only the join elaborates them. -/
def glue (c : Syntax) : CommandElabM Unit := do
  unless ← fanout do run c

end Tarn.Tx.DAG.Resume
