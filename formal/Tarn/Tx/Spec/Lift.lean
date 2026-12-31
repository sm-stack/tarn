/- Proof-side tools for lifting a source claim to an explicit Runs statement.
   The tactic consumes a kernel-checked dispatch theorem and a method hit.
   The suggestions are text only. -/
import Tarn.Tx.Spec.Auto
import Tarn.Tx.Spec.Axioms
import Tarn.Tx.Tables

namespace Tarn.Tx.Spec
open Lean Meta Elab Tactic

register_option tarn.warnHashBinder : Bool := {
  defValue := false
  descr := "warn during migration about unbounded mapping premises"
}

/-- Mirrors the definition tiers of pins.rs. The audit checks the full closure. -/
def tiers : List String := [
  "Tarn.Lang",
  "Tarn.Plain",
  "Tarn.Tx.Tree",
  "Tarn.Machine",
  "Tarn.Core",
  "Tarn.Bn254",
  "Tarn.Surface.Return",
  "Tarn.Surface.Word",
  "Tarn.Surface.Types",
  "Tarn.Surface.CheckedDef",
  "Tarn.Surface.AbiRead",
  "Tarn.SolidityABI",
  "Tarn.Surface.Dispatch",
  "Tarn.Tx.Run",
  "Tarn.Tx.Answers",
  "Tarn.Tx.Invariants",
  "Tarn.Tx.Claims",
  "Tarn.Tx.Ghost",
  "Tarn.Tx.ImageDef",
  "Tarn.Tx.Actions",
  "Tarn.Tx.Signed",
  "Tarn.Tx.Precompiles",
  "Tarn.Tx.Calls",
  "Tarn.Tx.Query",
  "Tarn.Tx.Typed",
  "Tarn.Tx.Encode",
  "Tarn.Tx.External",
  "Tarn.Tx.Field",
  "Tarn.Tx.Place",
  "Tarn.Tx.Bundle",
  "Tarn.Tx.Std",
  "Tarn.Tx.Std.Ownable",
  "Tarn.Tx.Std.ReentrancyGuard",
  "Tarn.Tx.Std.SafeERC20"
]

/-- Follow project readers but stop at library calls and recursive definitions. -/
partial def hashUnder (e : Expr) (x : FVarId) (seen : NameSet := {}) : MetaM Bool := do
  if !e.containsFVar x then return false
  let env ← getEnv
  if let some n := e.getAppFn.constName? then
    if [`Tarn.Tx.hashPair,`Tarn.keccakOf,`Tarn.Chain.hash].contains n then return true
    if !seen.contains n && ![`Tarn,`Init,`Std,`Lean].contains n.getRoot then
      if let some (.defnInfo d) := env.find? n then
        if ← hashUnder (d.value.beta e.getAppArgs) x (seen.insert n) then return true
  match e with
  | .app f a | .forallE _ f a _ | .lam _ f a _ => return (← hashUnder f x seen) || (← hashUnder a x seen)
  | .letE _ _ v b _ => hashUnder (b.instantiate1 v) x seen
  | .mdata _ b | .proj _ _ b => hashUnder b x seen
  | _ => return false

def checkStatement : TacticM Unit := withMainContext do
  let env ← getEnv
  let mut types := #[← getMainTarget]
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    types := types.push d.type
    if !(← isProp d.type) then continue
    forallTelescope d.type fun xs body => do
      for x in xs do
        let t ← inferType x
        if ![`Nat,`Tarn.Address,`Tarn.U256,`Tarn.Bytes32,`Tarn.Word256].any t.isAppOf then continue
        if ← xs.anyM fun y => do
          let b ← inferType y
          return b.containsFVar x.fvarId! && (b.isAppOf ``Membership.mem || b.isAppOf ``LT.lt || b.isAppOf ``LE.le)
        then continue
        if ← hashUnder body x.fvarId! then
          let msg := m!"{d.userName}: hash under unbounded binder {x}. Use finite SlotsApart or put the collision in the conclusion"
          if tarn.warnHashBinder.get (← getOptions) then logWarning msg else throwError msg
  let mut seen : NameSet := {}
  for t in types do
    for c in t.getUsedConstants do
      if seen.contains c then continue
      seen := seen.insert c
      let some i := env.getModuleIdxFor? c | continue
      let m := env.header.moduleNames[i.toNat]!
      if m.getRoot == `Tarn && !tiers.contains m.toString then
        logWarning m!"{c} in {m} is outside the definition tiers"

/-- Locate the table through the actual theorem, including namespaced entries. -/
def table (action : Name) : MetaM (Name × Nat) := do
  let env ← getEnv
  let code ← getConstInfo `Verified.bytecode
  for (name,methods) in External.tables.getState env do
    if code.type.getUsedConstants.contains name then
      if let some i := methods.idxOf? action then return (name,i)
  throwError "no method for {action} in Verified.bytecode"

private def localOf (head : Name) : TacticM Ident := do
  for d in ← getLCtx do
    if d.type.isAppOf head then return mkIdent d.userName
  throwError "no local of type {head}"

/-- The printer has no way to infer a deployment predicate or immutable values.
    The tactic can still use an explicit statement with a Deployed premise. -/
def requirePlainDeployment (bytecodeType : Expr) : MetaM Unit := do
  forallTelescope bytecodeType fun xs body => do
    unless xs.size == 2 && body.isAppOfArity ``Runs 4 &&
        body.getAppArgs[2]!.isConstOf `Verified.code do
      throwError "tx_runtime_spec? needs plain Verified.code. Write the deployment premise and immutable bytes explicitly"

private def returnsWords (ty : Expr) : MetaM Bool := do
  if ← isDefEq ty (toTypeExpr (List Nat)) then return true
  for n in [``U256, ``Address, ``Bytes32] do
    if ← isDefEq ty (mkConst n) then return false
  throwError "unsupported runtime return type {ty}. Expected List Nat, U256, Address or Bytes32"

private def argumentKind (ty : Expr) (encoded : Bool) : MetaM Name := do
  for n in [``Address, ``Bool, ``Bytes32, ``U256] do
    if ← isDefEq ty (mkConst n) then
      if encoded && n == ``Bytes32 then
        throwError "encoded Bytes32 arguments need an explicit method hit. Use calldata or supply a hit via tx_runtime"
      return n
  throwError "unsupported runtime argument type {ty}. Supply an explicit method hit"

/-- Select the ordinary or immutable form without guessing the immutable bytes. -/
private def model : TacticM Term := do
  let proof := mkCIdent `Verified.bytecode
  let size ← forallTelescope (← getConstInfo `Verified.bytecode).type fun xs _ => pure xs.size
  let state ← localOf ``Own
  if size == 2 then return ← `($proof _ $state)
  let cd ← localOf ``TxCall
  for d in ← getLCtx do
    let id := mkIdent d.userName
    if d.type.getAppFn.constName?.any (·.getString! == "Deployed") then
      if (← whnf d.type).isAppOf ``And then return ← `($proof _ $id.1 $cd $state $id.2)
      return ← `($proof _ rfl $cd $state $id)
  return ← `($proof _ (by first | rfl | assumption) $cd $state (by assumption))

private def supplied (h : Term) : TacticM (Term × Expr) := do
  let mut t := h
  let mut ty ← inferType (← elabTerm t none)
  while ty.isForall do
    let some d := (← getLCtx).findFromUserName? ty.bindingName! | break
    t ← `($t $(mkIdent d.userName))
    ty := ty.bindingBody!.instantiate1 d.toExpr
  return (t,ty)

/-- A typed hit for the scalar arguments understood by the ABI library. -/
private def hitProof (x : Expr) (encoded : Bool) : TacticM Term := do
  let some action := x.getAppFn.constName? | throwError "expected a named action"
  let (entry,i) ← table action
  let methods := mkCIdent (entry ++ `methods)
  let m ← `($methods[$(quote i)])
  let distinct := mkCIdent (entry ++ `distinct)
  let mut args : Array Term := #[]
  let mut xs ← `(())
  let mut dec ← `(ABI.Decodes.nil _)
  for a in x.getAppArgs.reverse do
    let t ← argumentKind (← inferType a) encoded
    let v ← PrettyPrinter.delab a
    xs ← `(($v,$xs))
    if t == ``Address then
      args := args.push (← `(ABI.Arg.address $v))
      dec ← `(ABI.Decodes.address (by assumption) $dec)
    else if t == ``Bool then
      args := args.push (← `(ABI.Arg.flag $v))
      dec ← `(ABI.Decodes.flag (by assumption) $dec)
    else if t == ``Bytes32 then
      dec ← `(ABI.Decodes.digest $dec)
    else
      args := args.push (← `(ABI.Arg.word $v))
      dec ← `(ABI.Decodes.word $dec)
  args := args.reverse
  let pay ← `(by first | exact Or.inr (by assumption) | exact Or.inl rfl)
  if encoded then
    return ← `(External.encoded_hit (m := $m) $distinct (List.getElem_mem _) [$args,*] $pay rfl
      (ABI.Arg.decode [$args,*]) rfl)
  let routed := (External.doors.getState (← getEnv)).any fun (n,a,b) => n == entry && (a || b)
  if routed then
    return ← `(External.route_hit (m := $m) $distinct (List.getElem_mem _) (by assumption) $pay (by assumption)
      (by first | rfl | simp only [ABI.MethodOf.invoke, ABI.readParams, ABI.readParam, *]))
  `(External.dispatch_method (m := $m) (xs := $xs) $distinct (List.getElem_mem _) (by assumption) $pay (by assumption) $dec)

syntax runtimeVia := " via " term

/-- Lift a dispatch proof, or a scalar method claim. An explicit hit can
    discharge a custom decoder or a structured ABI argument. -/
elab "tx_runtime" h:(ppSpace colGt term)? via:(runtimeVia)? : tactic => withMainContext do
  checkStatement
  let model ← model
  let some h := h | return ← evalTactic (← `(tactic| refine ⟨_, $model, ?_⟩))
  let (claim,ty) ← supplied ⟨h.raw⟩
  let some kind := ty.getAppFn.constName? | throwError "expected a claim"
  if ![``Tx.Succeeds,``Tx.OnSuccess,``Tx.RevertsWith,``Tx.Keeps].contains kind then
    return ← evalTactic (← `(tactic| first | exact ⟨_, $model, $claim⟩ | exact $model))
  let x := ty.getAppArgs[3]!
  let words ← returnsWords ty.getAppArgs[0]!
  let hit ← match via with
    | some v => pure (⟨v.raw[1]⟩ : Term)
    | none => hitProof x ((← getMainTarget).getUsedConstants.contains ``External.input)
  if kind == ``Tx.Keeps then
    evalTactic (← `(tactic| (refine ⟨_, $model, ?_⟩; rw [($hit)]; first | apply Tx.Keeps.words $claim | apply Tx.Keeps.returns $claim)))
  else
    let lift := mkCIdent (kind ++ (if words then `runsWords else `runs))
    let proof ← if words then `($lift $claim $model $hit) else `($lift $claim (fun n => [n.val]) $model $hit)
    evalTactic (← `(tactic| refine $proof ?_))
  evalTactic (← `(tactic| all_goals first | assumption | (repeat' first | assumption | apply And.intro) <;> tx_close))
end Tarn.Tx.Spec

namespace Tarn.Tx.Spec
open Lean Meta Elab Command

syntax runtimeMode := " as " ident

/-- Print an explicit statement. The source predicate and postcondition
    are applied to the actual call, including its encoded calldata. -/
elab "tx_runtime_spec? " name:ident " from " h:ident mode:(runtimeMode)? : command => do
  let hn ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo h
  let format := mode.map (fun x => x.raw[1].getId) |>.getD `encoded
  unless [`encoded, `calldata].contains format do throwError "expected encoded or calldata"
  let encoded := format == `encoded
  liftTermElabM do
    withLocalDeclD `cd (mkConst ``TxCall) fun _ => do
    forallTelescope (← getConstInfo hn).type fun xs ty => do
      let some k := ty.getAppFn.constName? | throwError "expected a method claim"
      unless [``Tx.OnSuccess,``Tx.Succeeds,``Tx.RevertsWith,``Tx.Keeps].contains k do
        throwError "expected a method claim"
      let as := ty.getAppArgs
      let act := as[3]!
      let words ← returnsWords as[0]!
      let kinds ← act.getAppArgs.mapM fun a => do argumentKind (← inferType a) encoded
      requirePlainDeployment (← getConstInfo `Verified.bytecode).type
      let some action := act.getAppFn.constName? | throwError "expected a named action"
      let (entry,i) ← table action
      let m := s!"{entry}.methods[{i}]"
      let mut binders := ""
      let mut args := #[]
      let mut vals := #[]
      let mut bounds := ""
      for x in xs do
        let t ← inferType x
        let n := toString (← ppExpr x)
        if let some j := act.getAppArgs.idxOf? x then
          let atWord := s!"cd.toCall {4+32*j}"
          if kinds[j]! == ``Address then
            bounds := bounds ++ s!" (bound{j} : {atWord} < 2^160)"
            args := args.push s!"(Address.ofWord ({atWord}))"
          else if kinds[j]! == ``Bool then
            bounds := bounds ++ s!" (bound{j} : {atWord} < 2)"
            args := args.push s!"(decide ({atWord} = 1))"
          else args := args.push s!"(Word256.read cd.toCall {4+32*j})"
          vals := vals.push (if kinds[j]! == ``Bool then s!".flag {n}" else s!".num {n}.val")
          if !encoded then continue
        else args := args.push n
        binders := binders ++ s!" ({n} : {← ppExpr t})"
      let mut lets := #[]
      let mut proof := toString h.getId
      if !encoded then
        binders := binders ++ s!" (sel : Prelude.selector cd.toCall = {m}.selector.toNat) (size : {4+32*vals.size} ≤ dataSize cd.toCall)" ++ bounds
        proof := s!"({proof} {String.intercalate " " args.toList})"
        for x in xs, a in args do
          if act.getAppArgs.contains x then
            lets := lets.push (x,s!"let {← ppExpr x} : {← ppExpr (← inferType x)}  := {a}\n        ")
      let cd := if encoded then s!"(External.input {m} [{String.intercalate ", " vals.toList}] cd)" else "cd"
      let showArg (j : Nat) := do
        let prefixText := String.join (lets.toList.filterMap fun (x,d) => if ty.getAppArgs[j]!.containsFVar x.fvarId! then some d else none)
        pure s!"({prefixText}{(toString (← ppExpr ty.getAppArgs[j]!)).replace "\n" "\n        "})"
      let pre := s!"{← showArg 2} {cd} s"
      let mut post := ""
      if k == ``Tx.Keeps then
        post := s!"(Preserves {← showArg 1}) (Leaves {← showArg 1})"
        binders := binders ++ s!" (inv : {← showArg 1} s)"
      else
        let q := s!"{← showArg 4} {cd} s"
        let rt ← ppExpr as[0]!
        let ret := if words then s!"{q} out t" else s!"∃ a : {rt}, out = [a.val] ∧ {q} a t"
        let rest := if k == ``Tx.OnSuccess then "| .reverts _ | .halts => True\n      | _ => False" else "| _ => False"
        post := (← showArg 1) ++ (if k == ``Tx.RevertsWith then s!" (· = .reverts ({q}))" else
          s!" fun\n      | .returns out t => {ret}\n      {rest}")
      let free := if encoded then "cd.value" else "callValue cd.toCall"
      logInfo m!"theorem {name.getId} (cd : TxCall) (s : Own){binders} (free : {free} = 0)\n    (pre : {pre}) :\n    ∃ r, Runs {cd} s Verified.code r ∧ r.wp {post} := by\n  tx_runtime {proof}"

end Tarn.Tx.Spec
