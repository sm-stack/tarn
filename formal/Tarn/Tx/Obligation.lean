/- The ordered proof generator uses one source-order budget for every
   declaration. The weights choose modules only. Every job is checked by Lean. -/
import Tarn.Tx.Limits
import Lean

namespace Tarn.Tx.DAG
open Lean Elab Command

namespace Obligation

/-- Cached imports can replay their own plans. The driver accepts only
    the requested producer, phase and entry. Zero is a completed batch. -/
def report (phase : String) (entry : Name) (count : Nat) : CommandElabM Unit := do
  let plan := Json.mkObj [("module",toJson (← getMainModule).toString),
    ("phase",toJson phase),("entry",toJson entry.toString),("count",toJson count)]
  logInfo m!"TarnPlan {plan.compress}"

end Obligation

namespace Resume
open Obligation

register_option tarn.shardWeight : Nat := {
  defValue := 0
  descr := "override the check budget with a smaller weight"
}

register_option tarn.shard : Nat := {
  defValue := 0
  descr := "zero for Data or the number of a sibling check, omitted for Join"
}

register_option tarn.pageChecks : Bool := {
  defValue := false
  descr := "use the page checker budget"
}

/-- Data records the checks while it traverses the program. A sibling
    elaborates just its own declarations, without finding the split points
    again. Every proof term goes through the usual kernel checks. -/
inductive Job where
  | command (c : Syntax)
  | valid (name : Name) (nodes graph : Expr) (size : Nat)

structure Scheduled where
  space : Name
  name : Name
  kind : Kind
  weight : Nat
  budget : Nat
  job : Job

initialize jobs : SimplePersistentEnvExtension Scheduled (Array Scheduled) ←
  registerSimplePersistentEnvExtension { addEntryFn := Array.push, addImportedFn := Array.flatten }

/-- Save the unelaborated path join alongside its checks. A later join
    replays this syntax in the kernel without rediscovering every jump. -/
initialize paths : SimplePersistentEnvExtension (Name × Syntax) (Array (Name × Syntax)) ←
  registerSimplePersistentEnvExtension {addEntryFn := Array.push, addImportedFn := Array.flatten}

end Resume
end Tarn.Tx.DAG
