/- Run the same generator in a data module, sibling checks and a join.
   Each check sees only data. The join uses the proofs by name and the
   kernel checks their types. -/
import Tarn.Tx.Reader
import Lean

namespace Tarn.Tx.DAG.Resume
open Lean Elab Command

open Obligation

private def budget : CommandElabM Nat := do
  let opts ← getOptions
  let limit := if opts.get `tarn.pageChecks false then pageBin else Obligation.bin
  let n := opts.get `tarn.shardWeight 0
  return if n == 0 then limit else min n limit

private def shard : CommandElabM Nat := return (← getOptions).get `tarn.shard 0

def fanout : CommandElabM Bool := return (← getOptions).contains `tarn.shard
def partly := fanout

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

def missing (name : Name) : CommandElabM Bool := do
  let env ← getEnv
  let full := (← getCurrNamespace) ++ name
  if name == `bytecode && env.contains full && (env.getModuleIdxFor? full).isNone then
    throwError "this module has stated {full} already"
  return !env.contains full

private def Job.run : Job → CommandElabM Unit
  | .command c => elabCommand c
  | .valid name nodes graph n => liftTermElabM <| Read.addValid name nodes graph n

def checkShard : CommandElabM Bool := do
  unless ← fanout do return false
  let i ← shard
  if i == 0 then return false
  let space ← getCurrNamespace
  let weight ← budget
  let tasks := (jobs.getState (← getEnv)).filter fun j => j.space == space && j.budget == weight && j.index == i
  if tasks.isEmpty then throwError "no checks for shard {i} of {space} at weight {weight}"
  for t in tasks do t.job.run
  return true

/-- Data can discharge one bin locally. The join sees exactly the same
    checked declarations whether they came from Data or its siblings. -/
def stop {α : Type} : CommandElabM α :=
  throw (.error .missing (.tagged `tarn.endData "end of data"))

def upTo (x : CommandElabM Unit) : CommandElabM Unit := withScope id do
  try x catch
    | .error at_ m =>
      unless m.hasTag (· == `tarn.endData) do throw (.error at_ m)
      let (bins,used) ← cursor
      let fits := bins == 1 && used ≤ (← budget)
      let space ← getCurrNamespace
      if fits then
        for t in jobs.getState (← getEnv) do
          if t.index != 0 && t.space == space && t.budget == (← budget) then t.job.run
      report "checks" .anonymous (if fits then 0 else bins)
    | e => throw e

private def schedule (name : Name) (job : Job) (kind : Kind) (n : Nat) : CommandElabM Unit := do
  unless ← missing name do return
  if ← fanout then
    let weight := kind.weight n
    let task : Scheduled := ⟨← getCurrNamespace,name,kind,weight,← budget,← selectShard weight,job⟩
    modifyEnv fun env => jobs.addEntry env task
    return
  job.run

def valid (name : Name) (nodes graph : Expr) (size : Nat) : CommandElabM Unit := do
  schedule name (.valid ((← getCurrNamespace) ++ name) nodes graph size) .graph size

private def declares (c : Syntax) : Option Name :=
  if c[0].isToken "kernel_rfl" then some c[1].getId
  else (c.find? (·.isOfKind ``Parser.Command.declId)).map (·[0].getId)

/-- Index zero belongs to the join. It consumes no sibling budget.
    Store syntax only, never an unchecked declaration. -/
private def record (name : Name) (c : Syntax) : CommandElabM Unit := do
  let t : Scheduled := ⟨← getCurrNamespace,name,.basic,0,← budget,0,.command c⟩
  modifyEnv fun env => jobs.addEntry env t

def obligation (kind : Kind) (size : Nat) (c : Syntax) : CommandElabM Unit := do
  match declares c with
  | some name =>
    if (c.find? (·.isToken "def")).isSome then
      if ← missing name then elabCommand c
    else schedule name (.command c) kind size
  | none => if ← fanout then record .anonymous c else elabCommand c

def weighted (weight : Nat) := obligation .page weight

def run (c : Syntax) : CommandElabM Unit := obligation .basic 1 c

/-- Glue terms can mention sibling proofs, so only the join elaborates them. -/
def glue (c : Syntax) : CommandElabM Unit := do
  if ← fanout then record .anonymous c else run c

/-- End the data traversal with the arguments of this particular join.
    The public claim is still constructed from the line in Statements. -/
def finish (args : Array Name) (large : Bool) (proof : Term) : CommandElabM Unit := do
  let ids := Syntax.node .none `tarn.args (args.map fun x => (mkIdent x).raw)
  let flag := (mkIdent (if large then `large else `small)).raw
  record `tarn.claim (.node .none `tarn.claim #[ids,flag,proof.raw])

def joinProof (args : Array Name) : CommandElabM (Option (Bool × Term)) := do
  if ← fanout then return none
  let space ← getCurrNamespace
  let steps := (jobs.getState (← getEnv)).filter fun t => t.space == space && t.index == 0
  let some last := steps.back? | return none
  let stale := m!"the recorded checks for {space} do not match this entry and its names; run tarn build again"
  let .command c := last.job | throwError stale
  unless last.name == `tarn.claim && c.isOfKind `tarn.claim && c.getNumArgs == 3 &&
      c[0].getArgs.map Syntax.getId == args && [`small,`large].contains c[1].getId &&
      steps.pop.all (·.name.isAnonymous) do throwError stale
  for t in steps.pop do t.job.run
  return some (c[1].getId == `large,⟨c[2]⟩)

end Tarn.Tx.DAG.Resume
