/- How the proof of a large entry goes over several modules. A command that makes
   one declaration after another leaves out those that a module imported has
   made, and stops after so many of its own. The module that imports this one
   runs the same command and goes on there. Nothing is taken on trust: what
   uses a declaration states it again, and the kernel compares the two.
   `Segments` has the option `tarn.checks`. -/
import Lean

namespace Tarn.Tx.DAG.Resume
open Lean Elab Command

/-- After how many theorems this module ends, or 0. -/
private def limit : CommandElabM Nat := return (← getOptions).get `tarn.checks 0

/-- Whether another module goes on after this one. -/
def partly : CommandElabM Bool := return (← limit) != 0

/-- The end of what this module proves, with what it leaves. A build reads that
    and writes one more module, or none where the claim is all that is left. -/
def stop {α : Type} (left := "the claim is for another module") : CommandElabM α :=
  throw (.error .missing (.tagged `tarn.checks left))

/-- Run `x` up to its end or to where `tarn.checks` ends it, and say why. -/
def upTo (x : CommandElabM Unit) : CommandElabM Unit := do
  try x catch
    | .error at_ m => if m.hasTag (· == `tarn.checks) then logInfo m else throw (.error at_ m)
    | e => throw e

/-- Whether `name` is still to be made here. The claim is what a command makes
    last, so one of this module is of a command before this one. -/
def missing (name : Name) : CommandElabM Bool := do
  let env ← getEnv
  let full := (← getCurrNamespace) ++ name
  if name == `bytecode && env.contains full && (env.getModuleIdxFor? full).isNone then
    throwError "this module has stated {full} already"
  return !env.contains full

/-- How many theorems this module has in the namespace. -/
private def made : CommandElabM Nat := do
  let space ← getCurrNamespace
  return (← getEnv).constants.foldStage2 (fun n name c => if c.isTheorem && space.isPrefixOf name then n+1 else n) 0

/-- Make the theorem `name` by `x`, unless it is there. -/
def once (name : Name) (x : CommandElabM Unit) : CommandElabM Unit := do
  unless ← missing name do return
  if (← partly) && (← limit) ≤ (← made) then stop "the rest is for another module"
  x

/-- The name that `c` declares. -/
private def declares (c : Syntax) : Option Name :=
  if c[0].isToken "kernel_rfl" then some c[1].getId
  else (c.find? (·.isOfKind ``Parser.Command.declId)).map (·[0].getId)

/-- `elabCommand`, by `once` where `c` has a name. -/
def run (c : Syntax) : CommandElabM Unit :=
  match declares c with
  | some name => once name (elabCommand c)
  | none => elabCommand c

end Tarn.Tx.DAG.Resume
