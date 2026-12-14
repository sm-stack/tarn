import Adder.Prelude

/-!
Optional source-to-source refinement before reification. Only the library
equations participate, never the ambient simp set. The result and a proof
of equality are submitted to Lean together before the reader sees them.
-/
register_simp_attr adder_refine
register_simp_attr adder_fact

namespace Adder.Library
open Lean Meta Elab Command

theorem word_lt (cd : Call) (o : Nat) : cd o < 2^256 := cd.word_lt o

theorem add_lt (a b : Nat) : wadd a b < 2^256 := Nat.mod_lt _ (Nat.two_pow_pos _)
theorem sub_lt (a b : Nat) : wsub a b < 2^256 := Nat.mod_lt _ (Nat.two_pow_pos _)
theorem mul_lt (a b : Nat) : wmul a b < 2^256 := Nat.mod_lt _ (Nat.two_pow_pos _)
theorem exp_lt (a b : Nat) : wexp a b < 2^256 := Nat.mod_lt _ (Nat.two_pow_pos _)

theorem flag_lt {a b : Nat} (h : wlt a b ≠ 0) : a < b := by
  unfold wlt at h
  split at h <;> simp_all

theorem flag_le {a b : Nat} (h : wiszero (wlt b a) ≠ 0) : a ≤ b := by
  by_cases h' : b < a
  · simp [wlt, wiszero, h'] at h
  exact Nat.le_of_not_lt h'

private def basic (p : Expr) : MetaM (Option Expr) := do
  if p.hasExprMVar then return none
  if !p.hasFVar then
    try
      if (← whnfD (← mkDecide p)).isConstOf ``Bool.true then
        return some (← mkDecideProof p)
    catch _ => pure ()
  -- ite_congr introduces exactly the hypothesis for the current arm.
  let assumption (q : Expr) : MetaM (Option Expr) := do (← getLCtx).findDeclRevM? fun d => do
    if ← isDefEq d.type q then return some d.toExpr
    return none
  if let some h ← assumption p then return some h
  let strict := p.isAppOfArity ``LT.lt 4
  unless strict || p.isAppOfArity ``LE.le 4 do return none
  let (x, y) := (p.appFn!.appArg!, p.appArg!)
  unless (← whnf (← inferType x)).isConstOf ``Nat do return none
  if strict then
    let cond ← mkEq (mkApp2 (mkConst ``wlt) x y) (mkNatLit 0)
    if let some h ← assumption (mkNot cond) then
      return some (mkApp3 (mkConst ``flag_lt) x y h)
    let lemma := match x.getAppFn.constName? with
      | some ``Call.word => some ``word_lt
      | some ``wadd => some ``add_lt
      | some ``wsub => some ``sub_lt
      | some ``wmul => some ``mul_lt
      | some ``wexp => some ``exp_lt
      | _ => none
    if let some lemma := lemma then
      let h := mkAppN (mkConst lemma) x.getAppArgs
      if ← withTransparency .all (isDefEq (← inferType h) p) then return some h
  else
    let flag := mkApp (mkConst ``wiszero) (mkApp2 (mkConst ``wlt) y x)
    if let some h ← assumption (mkNot (← mkEq flag (mkNatLit 0))) then
      return some (mkApp3 (mkConst ``flag_le) x y h)
  if let some (_, b, h) ← Read.bound x then
    let within ← mkAppM (if strict then ``LT.lt else ``LE.le) #[b, y]
    if !within.hasFVar && (← whnfD (← mkDecide within)).isConstOf ``Bool.true then
      return some (← mkAppM (if strict then ``Nat.lt_of_le_of_lt else ``Nat.le_trans)
        #[h, ← mkDecideProof within])
  return none

private partial def discharge : Simp.Discharge := fun p => do
  let p ← instantiateMVars p
  try
    if let some h ← basic p then return some h
    if p.isAppOfArity ``And 2 then
      let some a ← discharge p.appFn!.appArg! | return none
      let some b ← discharge p.appArg! | return none
      return some (← mkAppM ``And.intro #[a, b])
    let ctx ← Simp.mkContext (simpTheorems := #[← (← getSimpExtension? `adder_fact).get!.getTheorems])
    let (r, _) ← Meta.simp p ctx #[] (some fun q => do basic (← instantiateMVars q))
    if r.expr.isTrue then return some (← mkOfEqTrue (← r.getProof))
  catch _ => pure ()
  return none

-- The do elaborator shares a continuation between both arms of a guard.
-- Erase the dead call before zeta reduction to avoid duplicating the tail.
private def prepare (e : Expr) : CoreM Expr := do
  -- Open the generated dispatcher's handlers once, so a rule can see
  -- both the handler's guards and the actual calldata arguments.
  let routes := ABI.routes.getState (← getEnv)
  let e ← if routes.isEmpty then pure e else
    Core.transform e (pre := fun x => do
      if let .const n _ := x.getAppFn then
        if routes.any (·.1 == n) then
          if let .defnInfo info ← getConstInfo n then
            return .done (info.value.beta x.getAppArgs)
      return .continue)
  Core.transform e (post := fun x => do
    if x.isAppOfArity ``Bind.bind 6 && (x.getArg! 4).isAppOf ``MonadExcept.throw &&
        (x.getArg! 0).isConstOf ``May then
      return .done (mkApp3 (mkConst ``Except.error [0,0]) (mkApp (mkConst ``List [0]) (mkConst ``Nat))
        (x.getArg! 3) (x.getArg! 4).appArg!)
    -- Expose the ordinary calldata projection behind Prelude's aliases.
    if x.isAppOfArity ``Prelude.arg0 1 || x.isAppOfArity ``Prelude.arg1 1 ||
        x.isAppOfArity ``Prelude.argWord 2 then
      let info ← getConstInfo x.getAppFn.constName!
      return .done (info.value!.beta x.getAppArgs)
    -- Preserve shared computations, especially tuples with multiple consumers.
    if let .letE _ _ v b _ := x then
      if v.isLambda || v.isAppOf ``Call.word || v.isConst || v.nat?.isSome then
        return .done (b.instantiate1 v)
    return .continue)

/-- Produce a second reader input and prove it equal to the original.
    No theorem is emitted if none of the registered rules fires. -/
def refineEntry (name : Name) : CommandElabM Bool := do
  let some (.defnInfo info) := (← getEnv).find? name | return false
  let fast := name ++ `refined
  let some (value, proof) ← liftTermElabM (do
    let rs ← (← getSimpExtension? `adder_refine).get!.getTheorems
    let ctx ← Simp.mkContext (config := { memoize := false, zeta := false, zetaHave := false })
      (simpTheorems := #[rs]) (congrTheorems := ← getSimpCongrTheorems)
    let (r, stats) ← Meta.simp (← prepare info.value) ctx #[] (some discharge)
    unless stats.usedTheorems.toArray.any rs.isLemma do return none
    return some (r.expr, ← mkEqSymm (← r.getProof))) | return false
  liftCoreM <| addDecl (.defnDecl { info with name := fast, value })
  let type ← liftTermElabM <| mkEq (mkConst fast) (mkConst name)
  let same := fast ++ `same
  liftCoreM <| addDecl (.thmDecl { name := same, levelParams := [], type, value := proof })
  for dep in ← collectAxioms same do
    unless dep == ``propext || dep == ``Quot.sound do
      throwError "library refinement depends on {dep}"
  -- Keep the reader's ordinary range-loop conversion and compose its proof.
  let (fast, same) ← match ← (Read.counted fast).run' {} with
    | none => pure (fast, same)
    | some c => do
      let link := c ++ `original
      let proof ← liftTermElabM <| mkEqTrans (mkConst (c ++ `same)) (mkConst same)
      let type ← liftTermElabM <| inferType proof
      liftCoreM <| addDecl (.thmDecl { name := link, levelParams := [], type, value := proof })
      pure (c, link)
  if ← liftCoreM (Read.keepsArrays fast) then
    Read.declareArr fast (some (name, same)) (some name)
  else
    discard <| Read.declare fast false (some (name, same)) (some name)
  return true

end Adder.Library
