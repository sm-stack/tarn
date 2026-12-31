/- The ordered proof generator uses one source-order budget for every
   declaration. The weights choose modules only. Every job is checked by Lean. -/
import Lean

namespace Tarn.Tx.DAG
open Lean Elab Command

namespace Obligation

def portion := 80
def stretch := 512
def factStretch := 192
def visited := 1024
def bufferVisits := 384
def bufferSteps := 16
def bin := 192
def pageBin := 32
def turnBin := 512
def turnWeight (index size : Nat) := 1 + index + size / 512
def wideTurn := 192
def sourceLoops := 32
def lookups := 1024
def armThreshold := 8192
def stagedNodes := 8 * lookups
def wideBuffer := 4 * lookups
def armChunk := 512
def sourceThreshold := 65536
def sourcePasses := 5
def instructions := 90

def splitScalar (width other depth : Nat) : Bool :=
  (width > 1024 && depth < 8) ||
    (width > 96 && width ≤ 1024 && other > 4096 && depth < 80)

inductive Kind where
  | basic | graph | words | facts | nodes | block | path | buffer | page

def Kind.weight (kind : Kind) (n : Nat) : Nat :=
  match kind with
  | .basic => 1
  | .graph => 1 + n / 64
  | .words => 1 + n / 48
  | .facts => 1 + n / 16
  | .page => max 1 n
  | .nodes => 1 + n / 128
  | .block => 1 + n / 30
  -- A path retains the live buffer stack and its shared jump spans.
  -- Bound the number of such reductions in a sibling independently
  -- of how few instructions remain before the next call.
  | .path => 4
  | .buffer => 2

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
