/- Optional differential checker. Replay a doSeq in a sandbox after the
   normal elaborator succeeds. No replayed term enters the user's program. -/
import Tarn.Surface.Read.StdDo

open Lean Meta Elab Term

register_option tarn.stdDoDiff : Bool := {
  defValue := false
  descr := "check both Lean do elaborators against Forward and emit TSV to stdout"
}

namespace Tarn.Read.StdDo.Diff

private partial def writes (s : Syntax) (raw : Bool) : Array (Bool × String.Pos.Raw) := Id.run do
  let mut out := #[]
  if (Surface.StdDo.store? s).isSome then
    if let some pos := s.getPos? then out := out.push (raw, pos)
  for a in s.getArgs do out := out ++ writes a (raw || Surface.StdDo.isUnchecked s)
  return out

private def report (block : DoSeq) (explicitMode : Bool) (mode stage : String)
    (hb ns : Nat) (norm eq : String) (changed : Bool) (msg := "") : TermElabM Unit := do
  let map ← getFileMap
  let pos := map.toPosition ((← getRef).getPos?.getD 0)
  let mut stores := #[]
  for (raw,p) in writes block explicitMode do
    let loc := map.toPosition p
    stores := stores.push s!"{if raw then "u" else "c"}{loc.line}:{loc.column}"
  let name := (← getDeclName?).getD .anonymous
  let fields := #[← getFileName, s!"{pos.line}", s!"{pos.column}", toString name,
    if explicitMode then "kernel" else "view", mode, stage, toString hb, toString ns,
    norm, eq, toString changed, String.intercalate "," stores.toList,
    ((msg.replace "\n" " ").replace "\t" " ").take 300 |>.toString]
  IO.println ("STD_DO\t" ++ String.intercalate "\t" fields.toList)

/-- Close over the local context and ask the kernel to check the exact
    statement, including any conversion left implicit by simp. -/
private def certify (lhs rhs proof : Expr) : TermElabM String := do
  let vars := (← getLCtx).getFVarIds.map mkFVar
  let type ← mkForallFVars vars (← mkEq lhs rhs)
  let value ← mkLambdaFVars vars proof
  let type ← instantiateMVars type
  let value ← instantiateMVars value
  let name ← Lean.Core.mkFreshUserName `stdDoDiff
  let levelParams := (collectLevelParams (collectLevelParams {} type) value).params.toList
  addDecl (.thmDecl {name, type, value, levelParams})
  let deps ← collectAxioms name
  unless deps.all (#[``propext, ``Quot.sound].contains ·) do
    throwError "unexpected proof dependencies {deps}"
  return toString deps.toList

-- Expanding large scalar helpers up front can duplicate their arguments.
-- Retry only when the implicit conversion between the two terms is costly.
private def expandHelpers (e : Expr) : MetaM Expr := do
  let env ← getEnv
  let fuel ← IO.mkRef 256
  Meta.transform e (pre := fun x => do
    let some c := x.getAppFn.constName? | return .continue
    unless Surface.Forward.pureHelpers.hasTag env c do return .continue
    let left ← fuel.get
    if left == 0 then throwError "scalar helper expansion budget exceeded"
    fuel.set (left - 1)
    if let some val ← unfoldDefinition? x then return .visit val
    return .continue)

private def compare (legacy core : Expr) : TermElabM Expr := do
  let lhs ← normalize legacy true
  let attempt (e : Expr) := do
    let rhs ← normalize e true
    unless ← limited .default (isDefEq lhs.expr rhs.expr) (budget := 20000) do
      throwError "normal forms differ after Core and monad rewrites"
    mkEqTrans (← lhs.getProof) (← mkEqSymm (← rhs.getProof))
  tryCatchRuntimeEx (attempt core) fun ex => do
    unless ex.isMaxRecDepth || ex.isMaxHeartbeat do throw ex
    attempt (← expandHelpers core)

private def replay (block : DoSeq) (expected legacy : Expr)
    (explicitMode changed old : Bool) : TermElabM Unit := do
  let save ← Term.saveState
  let progress ← IO.mkRef ("elab", 0, 0, "-")
  let mode := if old then "MProd" else "Prod"
  tryCatchRuntimeEx (do
    let stx ← if explicitMode then `(kernel_do_std $block) else `(tarn_do_std $block)
    let config := fun (opts : Options) =>
      (opts.setBool `tarn.stdDoDiff false).setBool `backward.do.legacy old
    let raw ← withOptions config <| withoutErrToSorry do
      let e ← elabTermEnsuringType stx expected
      synthesizeSyntheticMVarsNoPostponing
      instantiateMVars e
    if raw.hasMVar then throwError "unresolved metavariables"
    progress.set ("normalize", 0, 0, "-")
    let start ← IO.getNumHeartbeats
    let clock ← IO.monoNanosNow
    let r ← normalize raw
    let ns := (← IO.monoNanosNow) - clock
    let hb := (← IO.getNumHeartbeats) - start
    progress.set ("norm-proof", hb, ns, "-")
    let norm ← certify raw r.expr (← r.getProof)
    progress.set ("equality", hb, ns, norm)
    let proof ← compare legacy r.expr
    let eq ← certify legacy r.expr proof
    report block explicitMode mode "pass" hb ns norm eq changed
  ) fun ex => do
    let (stage,hb,ns,norm) ← progress.get
    report block explicitMode mode stage hb ns norm "-" changed (← ex.toMessageData.toString)
  save.restore true

def check (block : DoSeq) (expected : Expr) (explicitMode : Bool)
    (original : TermElabM (Expr × Bool)) : TermElabM Expr := do
  unless tarn.stdDoDiff.get (← getOptions) do return (← original).1
  let (legacy,changed) ← try original catch ex =>
    report block explicitMode "-" "legacy" 0 0 "-" "-" false (← ex.toMessageData.toString)
    throw ex
  if legacy.hasSorry then
    report block explicitMode "-" "legacy" 0 0 "-" "-" changed "legacy elaboration reported errors"
    return legacy
  for old in [false, true] do
    withoutModifyingEnv <| replay block (← instantiateMVars expected) legacy explicitMode changed old
  return legacy

end Tarn.Read.StdDo.Diff
