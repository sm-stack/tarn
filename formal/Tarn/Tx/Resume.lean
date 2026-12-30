/- Run the same generator in a data module, sibling checks and a join.
   Each check sees only data. The join uses the proofs by name and the
   kernel checks their types. The serial option remains for small fixtures. -/
import Tarn.Tx.Reader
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

private def selectShard (weight : Nat) : CommandElabM Nat := do
  let (index,used) ← cursor
  let (i,w) := if used > 0 && used + weight > (← budget) then (index+1,weight) else (index,used+weight)
  modifyScope fun s => {s with opts := (s.opts.set `tarn.currentShard i).set `tarn.usedWeight w}
  return i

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

private def Job.run : Job → CommandElabM Unit
  | .command c => elabCommand c
  | .valid name nodes graph n => liftTermElabM <| Read.addValid name nodes graph n

def checkShard : CommandElabM Bool := do
  unless ← fanout do return false
  let i ← shard
  if i == 0 then return false
  let space ← getCurrNamespace
  let weight ← budget
  let tasks := (jobs.getState (← getEnv)).filter fun j => j.space == space && j.weight == weight && j.index == i
  if tasks.isEmpty then throwError "no checks for shard {i} of {space} at weight {weight}"
  for t in tasks do t.job.run
  return true

private def schedule (name : Name) (job : Job) (weight := 1) : CommandElabM Unit := do
  unless ← missing name do return
  if ← fanout then
    let task : Scheduled := ⟨← getCurrNamespace,← budget,← selectShard (max 1 weight),job⟩
    modifyEnv fun env => jobs.addEntry env task
    return
  if (← limit) != 0 && (← limit) ≤ (← made) then stop "the rest is for another module"
  job.run

def valid (name : Name) (nodes graph : Expr) (size : Nat) : CommandElabM Unit := do
  schedule name (.valid ((← getCurrNamespace) ++ name) nodes graph size) (1 + size/64)

private def declares (c : Syntax) : Option Name :=
  if c[0].isToken "kernel_rfl" then some c[1].getId
  else (c.find? (·.isOfKind ``Parser.Command.declId)).map (·[0].getId)

def weighted (weight : Nat) (c : Syntax) : CommandElabM Unit := do
  match declares c with
  | some name =>
    if (c.find? (·.isToken "def")).isSome then
      if ← missing name then elabCommand c
    else schedule name (.command c) weight
  | none => unless ← fanout do elabCommand c

def run (c : Syntax) : CommandElabM Unit := weighted 1 c

/-- Glue terms can mention sibling proofs, so only the join elaborates them. -/
def glue (c : Syntax) : CommandElabM Unit := do
  unless ← fanout do run c

end Tarn.Tx.DAG.Resume
