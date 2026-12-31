/- Proof-side dispatch and structural derivation. Each method gets the
   name recorded by the frontend, including when its selector is an alias. -/
import Tarn.Tx.Spec.Footprint

namespace Tarn.Tx.Spec
open Lean Meta Elab Tactic

private def methodsFor (env : Environment) (entry : Name) : MetaM (Array Name) := do
  let some (_,xs) := (External.tables.getState env).find? (·.1 == entry) |
    throwError "unknown method table {entry}"
  return xs

/-- Extract all scalar heads the decoder knows, retaining the original
    evidence for a trailing tuple, array or dynamic argument. -/
macro "tx_decode " d:ident : tactic =>
  `(tactic| (
    have rest := $d
    repeat' first
      | (obtain ⟨arg,rest⟩ := ABI.Decodes.address_eq rest; try rw [arg])
      | (obtain ⟨arg,rest⟩ := ABI.Decodes.word_eq rest; try rw [arg])
      | (obtain ⟨arg,rest⟩ := ABI.Decodes.flag_eq rest; try rw [arg])
      | (obtain ⟨arg,rest⟩ := ABI.Decodes.digest_eq rest; try rw [arg])
      | (obtain ⟨arg,_,rest⟩ := ABI.Decodes.field_eq rest; try rw [arg])
    try dsimp only [External.run]))

syntax methodPred := " using " term
syntax sweepHints := " [" term,* "]"

/-- Split the table. The raw form keeps the original decoder witness for
    projects with their own structured argument lemmas. -/
elab "tx_methods" rawMode:(&"raw")? pred:(methodPred)? : tactic => withMainContext do
  let env ← getEnv
  let goal ← getMainTarget
  let some (entry,ms) := (External.tables.getState env).find? (fun (e,_) => goal.getUsedConstants.contains e) |
    throwError "no dispatch entry in target"
  let some run := goal.find? (fun e => e.isAppOfArity entry 2) | throwError "expected a call of {entry}"
  let p ← match pred with
    | some h => pure (⟨h.raw[1]⟩ : Term)
    | none => PrettyPrinter.delab (mkLambda `r .default (mkConst ``Run) (← kabstract goal run))
  let route := (External.doors.getState env).any fun (n,a,b) => n == entry && (a || b)
  let list := mkCIdent (entry ++ `methods)
  if route then
    evalTactic (← `(tactic| refine External.route_all (P := $p) (by first | assumption | intro; trivial) ?_ ?_ ?_))
  else
    evalTactic (← `(tactic| refine External.dispatch_all (P := $p) (by first | assumption | intro; trivial) ?_))
  let rest := (← getGoals).tail
  setGoals [← getMainGoal]
  evalTactic (← `(tactic| simp only [$list:ident, List.forall_mem_cons]))
  let mut goals := #[]
  for n in ms do
    evalTactic (← `(tactic| refine And.intro ?_ ?_))
    let [g,tail] ← getGoals | throwError "unexpected method table"
    let (_,g) ← if route then g.introN 1 [`xs] else g.introN 3 [`sel,`xs,`dec]
    setGoals [g]
    evalTactic (← `(tactic| try dsimp only [External.run]))
    if !route && rawMode.isNone then evalTactic (← `(tactic| tx_decode $(mkIdent `dec)))
    for g in ← getGoals do
      g.setTag (.mkSimple n.getString!)
      goals := goals.push g
    setGoals [tail]
  evalTactic (← `(tactic| exact nofun))
  setGoals (goals.toList ++ rest)

open Command in
private def deriveOne (prop : Term) (n : Name) (plain : Bool) (prior : NameSet) : CommandElabM Unit := do
  let c ← getConstInfo n
  let some body := c.value? | throwError "no body for {n}"
  let args ← liftTermElabM <| forallTelescope c.type fun xs _ =>
    pure (xs.mapIdx fun i _ => mkIdent (.mkSimple s!"arg{i}"))
  let f := mkCIdent n
  let app ← `($f $args*)
  let name := mkIdent (.mkSimple (n.getString! ++ "_plain"))
  let deps := body.getUsedConstants
  let usingArgs := (deps.filter prior.contains).map fun d => (⟨(mkIdent (.mkSimple (d.getString! ++ "_plain"))).raw⟩ : Term)
  let opens := (deps.filter fun d => d matches .str _ "emit" | .str _ "set").map mkCIdent
  if plain then
    let uses := usingArgs.push (← `(True.intro))
    let fs := #[f] ++ opens
    if args.isEmpty then
      elabCommand (← `(private theorem $name : Tx.Plain $app := by tx_plain [$fs,*] using $uses,*))
    else
      elabCommand (← `(private theorem $name {$args*} : Tx.Plain $app := by tx_plain [$fs,*] using $uses,*))
  else
    if args.isEmpty then
      elabCommand (← `(private instance : $prop $app := by unfold $f; (try dsimp only); infer_instance))
    else
      elabCommand (← `(private instance {$args*} : $prop $app := by unfold $f; (try dsimp only); infer_instance))

private partial def callees (n : Name) (seen : NameSet) : MetaM (NameSet × Array Name) := do
  let env ← getEnv
  if seen.contains n || generated env n || n.isInternal then return (seen,#[])
  let some (.defnInfo c) := env.find? n | return (seen,#[])
  unless ← forallTelescope c.type fun _ t => pure (t.isAppOf ``Tx) do return (seen,#[])
  if let some i := env.getModuleIdxFor? n then
    if env.header.moduleNames[i.toNat]!.getRoot == `Tarn then return (seen,#[])
  if n.getString! == "emit" then return (seen,#[])
  let mut visited := seen.insert n
  let mut out := #[]
  for dep in c.value.getUsedConstants do
    let (next,ds) ← callees dep visited
    visited := next
    out := out ++ ds
  return (visited,out.push n)

open Command in
elab "tx_derive " prop:term:max " for " fs:ident,+ : command => do
  let mut seen : NameSet := {}
  let plain := prop.raw.isIdent && prop.raw.getId.getString! == "Plain"
  for f in fs.getElems do
    let n ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo f
    let env ← getEnv
    if (External.tables.getState env).any (·.1 == n) then
      for root in ← liftTermElabM (methodsFor env n) do
        let (_,deps) ← liftTermElabM (callees root seen)
        for dep in deps do
          deriveOne prop dep plain seen
          seen := seen.insert dep
    else
      deriveOne prop n plain seen
      seen := seen.insert n

end Tarn.Tx.Spec

namespace Tarn.Tx.Spec
open Lean Meta Elab Tactic

/-- The method branches contain the handlers with their actual arguments.
    Try the named derivation first, then a structural proof of the handler. -/
elab "tx_plain_method" : tactic => withMainContext do
  let tag ← (← getMainGoal).getTag
  let n := mkIdent (.mkSimple (tag.getString! ++ "_plain"))
  let goal ← getMainTarget
  let some m := goal.find? (fun e => e.isConst && e.constName!.getString! == tag.getString!) |
    return ← evalTactic (← `(tactic| (refine Tx.Asks.ofRun ?_ _ _; tx_plain [])))
  let f := mkCIdent m.constName!
  evalTactic (← `(tactic| first
    | exact Tx.Asks.ofRun $n _ _
    | refine Tx.Asks.ofRun ?_ _ _
      tx_plain [$f]))

private def sweep (hs : Array Term) (report : Bool) : TacticM Unit := withMainContext do
  checkStatement
  let given ← if hs.isEmpty then `(tactic| fail) else `(tactic| first $[| refine $hs]*)
  if ← tryTactic (withoutRecover <| evalTactic given) then
    if report then logInfo "entry: supplied proof"
    return
  if (← getMainTarget).isAppOf ``Upholds then
    evalTactic (← `(tactic| refine ⟨?_,?_,?_⟩))
    evalTactic (← `(tactic| first | exact Framed.transfer | $given:tactic))
    evalTactic (← `(tactic| focus
      intro cd s ok
      first
        | $given:tactic
        | tx_methods raw
          all_goals tx_plain_method))
    evalTactic (← `(tactic| intro cd s ok i))
  else evalTactic (← `(tactic| intros))
  if ← tryTactic (withoutRecover <| evalTactic given) then return
  evalTactic (← `(tactic| tx_methods raw))
  let mut pending := #[]
  for g in ← getGoals do
    setGoals [g]
    let tag ← g.getTag
    let method := (← g.getType).find? fun e => e.isConst && e.constName!.getString! == tag.getString!
    let op ← match method with
      | some e => `(tactic| unfold $(mkCIdent e.constName!))
      | none => `(tactic| skip)
    let lifted ← if hs.isEmpty then `(tactic| fail) else
      `(tactic| first $[| exact Does.run $hs (by assumption)]*)
    let mut closed := false
    for (label,step) in #[("given",given),("step",lifted),("read",← `(tactic| exact Does.reads (by assumption))),
        ("frame",← `(tactic| (
            refine Does.run ?_ (by assumption)
            $op:tactic
            tx_vc [Does.offWrite (by tx_apart) ?_,
              Does.offField (Field.set_address _ rfl _ _) (by tx_apart) ?_,
              Does.offField (Field.set_uint256 _ rfl _ _) (by tx_apart) ?_,
              Does.offField (Field.set_bool _ rfl _ _) (by tx_apart) ?_]
            all_goals first | assumption | exact fun _ p => p)))] do
      if ← tryTactic (withoutRecover <| evalTactic (← `(tactic| solve | $step:tactic))) then
        if report then logInfo m!"{tag}: {label}"
        closed := true
        break
    unless closed do
      if report then g.withContext do
        if let some m := method then
          if let some value := (← getConstInfo m.constName!).value? then
            if let some w := value.find? (·.isAppOfArity ``sstore 2) then
              logInfo m!"{tag}: check write at {w.getAppArgs[0]!}"
        logInfo m!"{tag}: unresolved {← g.getType}"
      if ← tryTactic (withoutRecover <| evalTactic (← `(tactic| refine Does.run ?_ (by assumption)))) then
        let step ← getMainGoal
        step.setTag tag
        pending := pending.push step
      else
        pending := pending.push g
  setGoals pending.toList

elab "tarn_invariant" hs:(sweepHints)? : tactic =>
  sweep (hs.map (fun a => a.raw[1].getSepArgs.map (fun t => ⟨t⟩)) |>.getD #[]) false
elab "tarn_invariant?" hs:(sweepHints)? : tactic =>
  sweep (hs.map (fun a => a.raw[1].getSepArgs.map (fun t => ⟨t⟩)) |>.getD #[]) true

end Tarn.Tx.Spec
