import Tarn.Surface.Read.Reify
import Tarn.Surface.Read.Transform

namespace Tarn.Read

open Lean Meta Elab Term Command

register_option tarn.kernelHeartbeats : Nat := {
  defValue := 200000
  descr := "how much work Lean's kernel may do over one equation of a source declaration before it is given up, in the thousands of `maxHeartbeats`"
}

/-- Bound the work of checking a single source equation, including user
    definitions whose reduction cost is unknown to the reader. The kernel
    can count on from one check to the next in a thread, so each equation has
    a thread of its own. The count is then of this equation alone, and neither
    the machine nor its load changes it. -/
def addWithin (decl : Declaration) : CoreM (Option Exception) := do
  let limit := tarn.kernelHeartbeats.get (← getOptions)
  let env ← getEnv
  let check : CoreM Unit :=
    withOptions (fun o => maxHeartbeats.set (Elab.async.set o false) limit) <| addDecl decl
  let (used, failed) ← fun ctx state => do
    -- An interruption is no error `try` catches in `CoreM`: it is caught one monad down.
    let act : BaseIO (Nat × Option Exception) := do
      let r ← (check ctx state).toBaseIO
      return (← IO.getNumHeartbeats, match r with | .ok _ => none | .error e => some e)
    IO.wait (← BaseIO.asTask act (prio := .dedicated))
  -- What the command as a whole may use counts it too.
  IO.addHeartbeats used
  let some e := failed | return none
  if e.isInterrupt then throw e
  if (← e.toMessageData.toString).startsWith "(kernel) deterministic timeout" then
    setEnv env
    let count := if limit % 1000 == 0 then s!"{limit / 1000} million" else s!"{limit} thousand"
    throwError "Lean's kernel did not finish an equation in {count} heartbeats {""
      }(`set_option tarn.kernelHeartbeats`). Try splitting the function into smaller `internal` helpers."
  return some e

/-- Submit an ordered witness equality directly to the kernel. -/
elab "kernel_rfl " n:ident " : " t:term : command => do
  let (type, value) ← liftTermElabM do
    let type ← instantiateMVars (← elabType t)
    forallTelescope type fun xs body => do
      let some (_, lhs, _) := body.eq? | throwError "not an equation: {body}"
      return (type, ← mkLambdaFVars xs (← mkEqRefl lhs))
  let name := (← getCurrNamespace) ++ n.getId
  if let some e ← liftCoreM <| addWithin (.thmDecl { name, levelParams := [], type, value }) then throw e

def checkEquation (name : Name) (lhs rhs pr : Expr) : MetaM Unit := do
  let type ← mkEq lhs rhs
  if let some ex ← addWithin (.thmDecl {name, type, value := ShareCommon.shareCommon pr, levelParams := []}) then throw ex

deriving instance Lean.ToExpr for Op
deriving instance Lean.ToExpr for Precompile
end Tarn.Read
