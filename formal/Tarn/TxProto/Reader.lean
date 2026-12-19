/- Tx is an opt-in frontend for Tarn.Read. Surface.Pure imports no Tx module. -/
import Tarn.Surface.Read
import Tarn.TxProto.Actions
import Tarn.TxProto.Export

namespace Tarn.Read
open Lean Meta Elab Command TxProto

-- An atom carries the underlying Nat in Reading. Keep the U256 constructor
-- only until its projection or the next checked arithmetic action.
private def taggedWord (x : Nat) : U256 := Word256.ofNat x

private def scalarArg (e : Expr) : Expr :=
  let e := e.consumeMData
  let e := if e.isAppOf ``Word256.val then e.appArg!.consumeMData else e
  if e.isConstOf ``U256.max then mkRawNatLit U256.max.val
  else if e.isAppOf ``taggedWord then e.appArg! else e

private def taggedCont (k : Expr) : Expr :=
  .lam `x (mkConst ``Nat) (k.beta #[mkApp (mkConst ``taggedWord) (.bvar 0)]) .default

private partial def txWords (e : Expr) : MetaM (Array Expr) := do
  let e := e.consumeMData
  if e.isAppOf ``List.nil then return #[]
  unless e.isAppOf ``List.cons do throwError "expected a literal list of symbolic words"
  return #[scalarArg e.appFn!.appArg!] ++ (← txWords e.appArg!)

-- Only expose wrappers that reduce in one step to a known primitive.
private def primitive (a : Expr) : MetaM Expr := do
  if let some b ← unfoldDefinition? a then
    if b.isAppOf ``mappingSlot || b.isAppOf ``logWord then return b
  return a

private def txHead (e : Expr) : MetaM (Option ActionHead) := do
  if let some b ← actionBody? ``Tx e then return some (.unfold b)
  if e.isAppOfArity ``_root_.ite 5 && (e.getArg! 0).isAppOf ``Tx then
    let p := (e.getArg! 1).consumeMData
    if p.isAppOf ``Eq then
      let cond ← mkEq (scalarArg p.appFn!.appArg!) (scalarArg p.appArg!)
      return some (.branch (e.getAppArgs.set! 1 cond))
    return some (.branch e.getAppArgs)
  if e.isAppOf ``Pure.pure then return some (.result e.appArg!)
  if e.isAppOf ``throw || e.isAppOf ``MonadExceptOf.throw then return some (.fail e.appArg!)
  unless e.isAppOfArity ``Bind.bind 6 do return none
  let a ← primitive (e.getArg! 4).consumeMData
  let k := e.appArg!.consumeMData
  let step (op : Name) (args : Array Expr := #[]) (typed := false) :=
    some (ActionHead.bind op args (if typed then taggedCont k else k))
  if a.isAppOf ``Core.req && a.appArg!.consumeMData.isAppOf ``List.nil then
    let b := a.appFn!.appArg!.consumeMData
    if b.isAppOf ``decide then return some (.guard (b.getArg! 0) k)
  if a.isAppOf ``Core.callWord then return step ``E.arg #[a.appArg!]
  if a.isAppOf ``Core.callSize then return step ``E.size
  if a.isAppOf ``Core.callValue then return step ``E.value
  if a.isAppOf ``TxProto.selector then return step ``Tarn.Op.shr #[a.appArg!]
  if a.isAppOf ``argument then return step ``E.arg #[a.appArg!] true
  if a.isAppOf ``mappingKey then return step ``E.hash2 #[mkRawNatLit 0, scalarArg a.appArg!]
  if a.isAppOf ``mappingSlot then
    return step ``E.hash2 (#[a.appArg!] ++ (← txWords a.appFn!.appArg!))
  if a.isConstOf ``caller then return step ``Effect.caller
  if a.isConstOf ``address then return step ``Effect.address
  if a.isAppOf ``readSlot then return step ``Effect.sload #[a.appArg!] true
  if a.isAppOf ``sload then return step ``Effect.sload #[a.appArg!]
  if a.isAppOf ``tload then return step ``Effect.tload #[a.appArg!]
  if a.isAppOf ``logWord then
    let ts ← txWords a.appFn!.appArg!
    unless ts.size ≤ 4 do throwError "LOG takes at most four topics"
    return step ``Effect.log (#[scalarArg a.appArg!] ++ ts)
  if a.getAppNumArgs ≥ 2 then
    let pair := #[scalarArg a.appFn!.appArg!, scalarArg a.appArg!]
    if a.isAppOf ``sstore then return step ``Effect.sstore pair
    if a.isAppOf ``tstore then return step ``Effect.tstore pair
    if a.isAppOf ``HAdd.hAdd then return step ``Tarn.Op.add pair true
    if a.isAppOf ``HSub.hSub then return step ``Tarn.Op.sub pair true
  throwError "unsupported Tx primitive {a.getAppFn}"

elab "ordered_ap% " f:ident : term => do
  let name ← realizeGlobalConstNoOverloadWithInfo f
  let (p, _) ← (readMay (mkConst name) false).run
    {imperative := true, action? := some txHead, path := #[name]}
  return p.appArg!.appArg!

-- A repeated key reduces in the symbolic history even when the address
-- itself is unknown. Reconcile that reduction with the concrete put.
private theorem tempSame (cd : TxCall) (s : Own) (k v : Nat) (f : Nat → Link.Entry) {r : Run}
    (h : f (v % W) cd (s.tstore k v) = r) :
    (tload k >>= f) cd (s.tstore k v) = r := by
  change f ((if k = k then v else s.temp k) % W) cd _ = _
  rw [ite_eq_left rfl]
  exact h

private partial def slotProof (s q : Expr) : MetaM Expr := do
  unless s.isAppOf ``Own.sstore do return mkApp2 (mkConst ``Link.baseSlot) s q
  let prev := s.getArg! 0
  let k := s.getArg! 1
  let v := s.getArg! 2
  if q == k then return mkApp3 (mkConst ``Link.sameSlot) prev k v
  let h ← slotProof prev q
  return mkAppN (mkConst ``Link.stepSlot) #[prev, q, k, v, (← inferType h).appArg!, h]

/-- Link one bind at a time. The rule's premise supplies the exact next
    expression and state. Pure reads reduce at the head only. -/
private partial def linkAction (cd s src : Expr) : MetaM Expr := do
  let e := src.headBeta.consumeMData
  if let some b ← actionBody? ``Tx e then return ← linkAction cd s b
  let continueWith (rule : Expr) : MetaM Expr := do
    let t ← inferType rule
    let premise := t.bindingBody!.bindingDomain!
    let lhs := premise.appFn!.appArg!
    let pr ← linkAction cd lhs.appArg!.headBeta lhs.appFn!.appFn!
    return mkApp2 rule (← inferType pr).appArg! pr
  if e.isAppOfArity ``_root_.ite 5 then
    let p := (e.getArg! 1).consumeMData
    unless p.isAppOf ``Eq do throwError "expected an equality in an ordered branch"
    let args := #[cd, s, p.appFn!.appArg!, p.appArg!, e.getArg! 3]
    let b := e.appArg!.consumeMData
    if b.isAppOf ``throw || b.isAppOf ``MonadExceptOf.throw then
      return ← continueWith (mkAppN (mkConst ``Link.elseFail) args)
    let yes ← linkAction cd s (e.getArg! 3)
    let no ← linkAction cd s b
    return mkAppN (mkConst ``Link.branch)
      (args ++ #[b, (← inferType yes).appArg!, (← inferType no).appArg!, yes, no])
  if e.isAppOf ``Pure.pure then
    let vs := e.appArg!.consumeMData
    if vs.isAppOf ``List.cons then
      let x := vs.appFn!.appArg!.consumeMData
      if x.isAppOf ``HMod.hMod then
        return mkApp3 (mkConst ``Link.returned) cd s x.appFn!.appArg!
    return ← mkEqRefl (mkApp2 e cd s)
  unless e.isAppOfArity ``Bind.bind 6 do throwError "unsupported ordered link {e}"
  let a ← primitive (e.getArg! 4).consumeMData
  let k := e.appArg!.consumeMData
  if a.isConstOf ``caller then return ← continueWith (mkApp3 (mkConst ``Link.sender) cd s k)
  if a.isAppOf ``Core.req then
    let p := (a.appFn!.appArg!.consumeMData.getArg! 0).consumeMData
    let x := p.appFn!.appArg!
    let y := p.appArg!
    if p.isAppOf ``Eq && (← isDefEq y (mkRawNatLit 0)) then
      return ← continueWith (mkApp4 (mkConst ``Link.zero) cd s x k)
    let r := if p.isAppOf ``LE.le then ``Link.le else ``Link.eq
    return ← continueWith (mkApp5 (mkConst r) cd s x y k)
  if a.isAppOf ``HAdd.hAdd || a.isAppOf ``HSub.hSub then
    let r := if a.isAppOf ``HAdd.hAdd then ``Link.add else ``Link.sub
    return ← continueWith (mkApp5 (mkConst r) cd s a.appFn!.appArg! a.appArg! k)
  if a.isAppOf ``tload && s.isAppOf ``Own.tstore then
    if ← isDefEq a.appArg! (s.getArg! 1) then
      return ← continueWith (mkApp5 (mkConst ``tempSame) cd (s.getArg! 0) a.appArg! (s.getArg! 2) k)
  if a.isAppOf ``readSlot && s.isAppOf ``Own.sstore then
    let h ← slotProof s a.appArg!
    return ← continueWith (mkAppN (mkConst ``Link.readUsing)
      #[cd, s, a.appArg!, k, (← inferType h).appArg!, h])
  if a.isAppOf ``sstore || a.isAppOf ``tstore || a.isAppOf ``logWord then
    let w ← withCanUnfoldPred (fun _ c => pure (c.name != ``TxProto.write)) (whnf a)
    unless w.isAppOf ``TxProto.write do throwError "expected a state update, got {w}"
    return ← continueWith (mkApp4 (mkConst ``Link.write) cd s w.appArg! k)
  let read ← withTransparency .all <| whnf (mkApp2 a cd s)
  unless read.isAppOf ``RunWith.pure do throwError "expected a read, got {read}"
  linkAction cd s (k.beta #[read.appFn!.appArg!])

private def linkEntry (name : Name) : MetaM Unit := do
  let lhs := mkConst name
  let rhs := mkApp (mkConst ``IR.denote) (mkApp (mkConst ``IR.plan) (mkConst (name ++ `read)))
  let proof ← withLocalDeclD `cd (mkConst ``TxCall) fun cd =>
    withLocalDeclD `pre (mkConst ``Own) fun pre => do
      let h ← linkAction cd pre lhs
      let h ← mkLambdaFVars #[pre] h
      let h ← mkAppM ``funext #[h]
      mkAppM ``funext #[← mkLambdaFVars #[cd] h]
  checkEquation (name ++ `stdCore) lhs rhs proof

@[command_elab plainKernel] def txKernel : CommandElab := fun stx => do
  let f := stx[1]
  let name ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo f
  unless (← getConstInfo name).type.isAppOf ``Tx do throwUnsupportedSyntax
  liftTermElabM <| checkControl name
  let id := mkIdent (`_root_ ++ name)
  let body := mkIdent (`_root_ ++ name ++ `read)
  elabCommand (← `(def $body : Ap := ordered_ap% $id))
  unless (← get).messages.hasErrors do liftTermElabM <| linkEntry name

end Tarn.Read
