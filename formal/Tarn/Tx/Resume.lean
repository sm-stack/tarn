/- Run the same generator in a data module, sibling checks and a join.
   Each check sees only data. The join uses the proofs by name and the
   kernel checks their types. -/
import Tarn.Tx.Reader
import Lean

namespace Tarn.Tx.DAG.Resume
open Lean Elab Command

open Obligation

/-- Check several equations with one kernel reduction cache. -/
def kernelAll (group : Ident) (ids : Array Ident) (ts : Array Term) : CommandElabM Unit := do
  unless !ids.isEmpty && ids.size == ts.size do throwError "invalid equation group"
  let space ← getCurrNamespace
  let mut members := #[]
  for (id : Ident) in ids, t in ts do
    let (type, value) ← liftTermElabM do
      let type ← instantiateMVars (← Term.elabType t)
      Meta.forallTelescope type fun xs body => do
        let some (_, lhs, _) := body.eq? | throwError "not an equation for {id}: {body}"
        return (type, ← Meta.mkLambdaFVars xs (← Meta.mkEqRefl lhs))
    members := members.push (space ++ id.getId, type, value)
  let mut (_, type, value) := members.back!
  for (_, t, p) in members.pop.reverse do
    value := mkApp4 (mkConst ``And.intro) t type p value
    type := mkApp2 (mkConst ``And) t type
  let name := space ++ group.getId
  let env ← getEnv
  let limit := Read.tarn.kernelHeartbeats.get (← getOptions)
  let failure ← liftCoreM <| withOptions (fun opts =>
    Read.tarn.kernelHeartbeats.set opts (limit * members.size)) <|
      Read.addWithin (.thmDecl { name, levelParams := [], type, value })
  if let some e := failure then
    setEnv env
    -- Diagnose individual members only on failure. Publish none of them.
    for (name, t, p) in members do
      let bad ← liftCoreM <| Read.addWithin (.thmDecl { name, levelParams := [], type := t, value := p })
      setEnv env
      if bad.isSome then throwError "kernel rejected equation {name}"
    throw e

/-- Project a member without elaborating or reducing its equation again. -/
def kernelPart (id group : Ident) (k : Nat) : CommandElabM Unit := do
  let space ← getCurrNamespace
  let src := space ++ group.getId
  let mut type := (← getConstInfo src).type
  let mut value := mkConst src
  for _ in [:k] do
    let_expr And a b := type | throwError "no member {k} of {src}"
    value := mkApp3 (mkConst ``And.right) a b value
    type := b
  if type.isAppOfArity ``And 2 then
    let (a,b) := (type.appFn!.appArg!, type.appArg!)
    value := mkApp3 (mkConst ``And.left) a b value
    type := a
  let name := space ++ id.getId
  if let some e ← liftCoreM <| Read.addWithin (.thmDecl { name, levelParams := [], type, value }) then
    throw e

private def budget : CommandElabM Nat := do
  let opts ← getOptions
  let limit := if opts.get `tarn.pageChecks false then pageBin else Obligation.bin
  let n := opts.get `tarn.shardWeight 0
  return if n == 0 then limit else min n limit

private def shard : CommandElabM Nat := return (← getOptions).get `tarn.shard 0

def fanout : CommandElabM Bool := return (← getOptions).contains `tarn.shard
def partly := fanout

/-- Keep a procedure's consecutive declarations together if they fit
    in one sibling. Only an oversized body needs an interval boundary
    inside it. Independent declarations at the root pack individually. -/
def partition (limit : Nat) (tasks : Array Scheduled) : Array (Array Scheduled) := Id.run do
  let mut bins := #[]
  let mut current := #[]
  let mut used := 0
  let mut start := 0
  while h : start < tasks.size do
    let owner := tasks[start].name.getPrefix
    let mut total := tasks[start].weight
    let mut stop := start + 1
    while !owner.isAnonymous && (tasks[stop]?).any (·.name.getPrefix == owner) do
      total := total + ((tasks[stop]?).map (·.weight)).getD 0
      stop := stop + 1
    if total ≤ limit && used + total > limit then
      bins := bins.push current
      current := #[]
      used := 0
    for task in tasks.extract start stop do
      if used > 0 && used + task.weight > limit then
        bins := bins.push current
        current := #[]
        used := 0
      current := current.push task
      used := used + task.weight
    start := stop
  return bins.push current

private def plan : CommandElabM (Array (Array Scheduled)) := do
  let space ← getCurrNamespace
  let limit ← budget
  let env ← getEnv
  -- A shared interface may already have discharged its own obligations.
  return partition limit ((jobs.getState env).filter fun j =>
    j.weight != 0 && j.space == space && j.budget == limit && !env.contains (space ++ j.name))

def savePath (name : Name) (c : Syntax) : CommandElabM Unit := do
  if ← fanout then
    let key := (← getCurrNamespace) ++ name
    modifyEnv fun env => paths.addEntry env (key,c)
  else elabCommand c

def replayPath (name : Name) : CommandElabM Bool := do
  let key := (← getCurrNamespace) ++ name
  let saved := (paths.getState (← getEnv)).filter (·.1 == key)
  for (_, c) in saved do elabCommand c
  return !saved.isEmpty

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
  let some tasks := (← plan)[i-1]? | throwError "no checks for shard {i} of {space}"
  if tasks.isEmpty then throwError "empty check shard {i} of {space}"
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
      let bins ← plan
      let head := bins.getD 0 #[]
      let fits := bins.size == 1 && head.foldl (fun n t => n + t.weight) 0 ≤ (← budget)
      if fits && !(← getOptions).get `tarn.plainFlat false then for task in head do task.job.run
      report "checks" .anonymous (if fits then 0 else bins.size)
    | e => throw e

private def schedule (name : Name) (job : Job) (kind : Kind) (n : Nat) : CommandElabM Unit := do
  unless ← missing name do return
  if ← fanout then
    let weight := kind.weight n
    let task : Scheduled := ⟨← getCurrNamespace,name,kind,weight,← budget,job⟩
    modifyEnv fun env => jobs.addEntry env task
    return
  job.run

def valid (name : Name) (nodes graph : Expr) (size : Nat) : CommandElabM Unit := do
  schedule name (.valid ((← getCurrNamespace) ++ name) nodes graph size) .graph size

private def declares (c : Syntax) : Option Name :=
  if ["kernel_rfl", "kernel_all", "kernel_part"].any c[0].isToken then some c[1].getId
  else (c.find? (·.isOfKind ``Parser.Command.declId)).map (·[0].getId)

/-- Only join commands have zero weight. Partition the checks independently.
    Store syntax only, never an unchecked declaration. -/
private def record (name : Name) (c : Syntax) : CommandElabM Unit := do
  let t : Scheduled := ⟨← getCurrNamespace,name,.basic,0,← budget,.command c⟩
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
  let steps := (jobs.getState (← getEnv)).filter fun t => t.space == space && t.weight == 0
  let some last := steps.back? | return none
  let stale := m!"the recorded checks for {space} do not match this entry and its names; run tarn build again"
  let .command c := last.job | throwError stale
  unless last.name == `tarn.claim && c.isOfKind `tarn.claim && c.getNumArgs == 3 &&
      c[0].getArgs.map Syntax.getId == args && [`small,`large].contains c[1].getId &&
      steps.pop.all (·.name.isAnonymous) do throwError stale
  for t in steps.pop do t.job.run
  return some (c[1].getId == `large,⟨c[2]⟩)

end Tarn.Tx.DAG.Resume
