import Lean
import Adder.Types

namespace Adder.Read
open Lean Meta

/-- Push an eliminator through a constructor choice. The condition is the
    tag. Immediately consumed variants need no materialized tag or padding. -/
theorem caseChoice {α β : Type} (p : Prop) [Decidable p] (x y : α) (k : α → β) :
    k (if p then x else y) = if p then k x else k y := by split <;> rfl

theorem bindIf {α β : Type} {m : Type → Type} [Bind m] (p : Prop) [Decidable p] (a b : m α) (k : α → m β) :
    (if p then a else b) >>= k = (if p then a >>= k else b >>= k) := by
  split <;> rfl

theorem raiseBind {α β : Type} (e : List Nat) (k : α → May β) :
    ((throw e : May α) >>= k) = throw e := rfl

theorem flagAnd (a b : Bool) : (a && b).toNat = wand a.toNat b.toNat := by cases a <;> cases b <;> rfl
theorem flagOr (a b : Bool) : (a || b).toNat = wor a.toNat b.toNat := by cases a <;> cases b <;> rfl
theorem flagNot (a : Bool) : (!a).toNat = wiszero a.toNat := by cases a <;> rfl
theorem flagNe {α : Type} [BEq α] (a b : α) : (a != b) = !(a == b) := rfl
theorem flagGuard (a : Bool) : (a = true) = (a.toNat = 1) := by cases a <;> simp
theorem addrLt (a b : Address) : (a < b) ↔ a.val < b.val := Iff.rfl
theorem addrLe (a b : Address) : (a ≤ b) ↔ a.val ≤ b.val := Iff.rfl
theorem addrGt (a b : Address) : (a > b) ↔ b.val < a.val := Iff.rfl
theorem addrGe (a b : Address) : (a ≥ b) ↔ b.val ≤ a.val := Iff.rfl

theorem boolEq (a b : Nat) : (decide (a = b)).toNat = weq a b := by
  by_cases h : a = b <;> simp [weq, h]

theorem natFlag (a b : Nat) : (a == b).toNat = weq a b := by simp [beq_iff_eq, weq, Bool.toNat]
theorem boolLt (a b : Nat) : (decide (a < b)).toNat = wlt a b := by
  by_cases h : a < b <;> simp [wlt, h]

theorem boolDecide (p : Prop) [Decidable p] : (decide p).toNat = if p then 1 else 0 := by
  split <;> simp_all

theorem boolIf (p : Prop) [Decidable p] (a b : Bool) :
    (if p then a else b).toNat = if p then a.toNat else b.toNat := by split <;> rfl

theorem addrFlag (a b : Address) : (a == b).toNat = weq a.val b.val := boolEq ..
theorem fpFlag {p : Nat} (a b : Fp p) : (a == b).toNat = weq a.val b.val := boolEq ..

theorem flagLt (a b : Nat) : (a < b) = (wlt a b ≠ 0) := by
  by_cases h : a < b <;> simp [wlt, h]

def nominal (t : Expr) : Bool :=
  t.isAppOf ``Word256 || t.isConstOf ``Address || t.isAppOf ``Fp

def variant (env : Environment) (n : Name) : Bool := Id.run do
  if n == ``Option then return true
  let some (.inductInfo i) := env.find? n | return false
  return !i.isRec && i.numIndices == 0 && i.ctors.length > 1 &&
    (env.getModuleIdxFor? n).all fun idx =>
      ![`Init, `Std, `Lean, `Adder].contains env.header.moduleNames[idx.toNat]!.getRoot

private def discrIndex (env : Environment) (e : Expr) : MetaM (Option Nat) := do
  let some n := e.getAppFn.constName? | return none
  if let some info ← getMatcherInfo? n then
    if info.numDiscrs == 1 && e.getAppNumArgs ≥ info.numParams + 2 + info.altInfos.size then
      return some (info.numParams + 1)
  if let some (.recInfo info) := env.find? n then
    if e.getAppNumArgs > info.getMajorIdx && variant env n.getPrefix then return some info.getMajorIdx
  if (n matches .str _ "casesOn") && variant env n.getPrefix then
    let i := (← getConstInfoInduct n.getPrefix).numParams + 1
    if e.getAppNumArgs > i then return some i
  return none

-- Reify a step by abstracting the two value projections. Check its equation
-- for arbitrary bounded inputs before using it under iterate.
private def eraseFold (fold : Expr) (ctx : Simp.Context) (methods : Simp.Methods) : MetaM Expr := do
  let #[d, inst, xs, init, step] := fold.getAppArgs | throwError "expected a saturated fold"
  let t := mkApp (mkConst ``Word256) d
  withLocalDeclD `a t fun a => withLocalDeclD `b t fun b => do
    let val := mkApp (mkConst ``Word256.val) d
    let (r, _) ← Simp.main (mkApp val (mkApp2 step a b)) ctx {} methods
    let raw ← withLocalDeclD `x (mkConst ``Nat) fun x => withLocalDeclD `y (mkConst ``Nat) fun y => do
      let body := r.expr.replace fun v =>
        if v.isAppOfArity ``Word256.val 2 && v.appArg! == a then some x
        else if v.isAppOfArity ``Word256.val 2 && v.appArg! == b then some y
        else none
      mkLambdaFVars #[x,y] body
    if raw.containsFVar a.fvarId! || raw.containsFVar b.fvarId! then
      throwError "cannot erase this fold step: {r.expr}"
    let h ← mkLambdaFVars #[a,b] (← r.getProof)
    return mkAppN (mkConst ``CallArray.erase) #[d,inst,xs,init,step,raw,h]

/-- Erase the type of each limb at its producer, leaving one array for the
    memory reader. No map loop or second buffer is generated. -/
theorem limbSet (xs : Array U256) (i : Nat) (x : U256) :
    (xs.set! i x).map Word256.val = (xs.map Word256.val).set! i x.val :=
  Array.map_setIfInBounds

theorem limbReplicate (n : Nat) (x : U256) :
    (Array.replicate n x).map Word256.val = Array.replicate n x.val :=
  Array.map_replicate

theorem limbLiteral (xs : List U256) :
    (Array.mk xs).map Word256.val = Array.mk (xs.map Word256.val) :=
  List.map_toArray

/-- Normalize only the user definitions on paths to typed operations or
    eliminators. Leave the decoder, word operations and loops opaque. -/
def lowerValue (rhs : Expr) (inline : NameSet) : MetaM (Expr × Expr) := do
  let env ← getEnv
  let mut rules : SimpTheorems := {}
  for lemma in [``limbSet, ``limbReplicate, ``limbLiteral, ``List.map_cons, ``List.map_nil, ``natFlag, ``flagAnd, ``flagOr, ``flagNot, ``flagNe, ``addrLt, ``addrLe, ``addrGt, ``addrGe,
      ``Word256.flag, ``Word256.valIf, ``boolEq, ``boolLt, ``boolIf, ``addrFlag, ``fpFlag,
      ``Word256.leVal, ``Word256.geVal, ``Word256.gtVal, ``Word256.eqVal, ``bindIf, ``raiseBind, ``pure_bind, ``bind_assoc] do
    rules ← rules.addConst lemma
  rules ← rules.addConst ``boolDecide (prio := 10)
  let ctx ← Simp.mkContext (config := {implicitDefEqProofs := false, maxSteps := 500000})
    (simpTheorems := #[rules])
  let methods := Simp.mkDefaultMethodsCore #[]
  let pre : Simp.Simproc := fun e => do
    if let some n := e.getAppFn.constName? then
      if inline.contains n || n == ``CallArray.get || n == ``CallArray.Reader.read || (`Adder.Surface).isPrefixOf n || n == ``currentCall || n == ``hashTwo || n == ``Word256.read ||
          n == `Adder.Prelude.BytesSlice.hash || n == `Adder.Prelude.BytesSlice.readByte then
        if let some b ← withTransparency .all (unfoldDefinition? e) then return .visit {expr := b}
    methods.pre e
  let post : Simp.Simproc := fun e => do
    if e.isAppOfArity ``Eq 3 && e.appArg!.isConstOf ``Bool.true then
      let x := e.getArg! 1
      if x.isAppOf ``Bool.and || x.isAppOf ``Bool.or || x.isAppOf ``Bool.not || x.isAppOf ``BEq.beq then
        let pr ← mkAppM ``flagGuard #[x]
        return .visit {expr := (← inferType pr).appArg!, proof? := some pr}
    if let some i ← discrIndex env e then
      let x := e.getArg! i
      if x.isAppOfArity ``_root_.ite 5 && variant env ((x.getArg! 0).getAppFn.constName?.getD .anonymous) then
        let f ← withLocalDeclD `v (x.getArg! 0) fun v =>
          mkLambdaFVars #[v] (mkAppN e.getAppFn (e.getAppArgs.set! i v))
        let pr ← mkAppM ``caseChoice #[x.getArg! 1,x.getArg! 3,x.appArg!,f]
        return .visit {expr := (← inferType pr).appArg!, proof? := some pr}
    if e.isAppOfArity ``Word256.val 2 || e.isAppOfArity ``Fp.val 2 || e.isAppOfArity ``Address.val 1 then
      let x := e.appArg!
      if !x.isFVar && !x.isAppOf ``CallArray.foldl && !x.isAppOf ``_root_.ite then
        let v ← withCanUnfoldPred (fun _ c => pure (c.name.getRoot != `Adder || c.name.getPrefix == ``Word256 ||
          c.name.getPrefix == ``Fp || c.name.getPrefix == ``Address)) (whnf x)
        if v.isAppOf ``Word256.mk || v.isAppOf ``Fp.mk || v.isAppOf ``Address.mk then
          return .visit { expr := v.appFn!.appArg! }
    if e.isAppOfArity ``LT.lt 4 then
      unless (← whnf (e.getArg! 0)).isAppOf ``Word256 do return ← methods.post e
      let d := (← whnf (e.getArg! 0)).appArg!
      let val := mkApp (mkConst ``Word256.val) d
      let pr := mkApp2 (mkConst ``flagLt) (mkApp val (e.getArg! 2)) (mkApp val e.appArg!)
      return .visit {expr := (← inferType pr).appArg!, proof? := some pr}
    methods.post e
  let inner := { methods with pre, post }
  let outer : Simp.Simproc := fun e => do
    if e.isAppOfArity ``Word256.val 2 && e.appArg!.isAppOfArity ``CallArray.foldl 5 then
      let pr ← eraseFold e.appArg! ctx inner
      return .visit {expr := (← inferType pr).appArg!, proof? := some pr}
    post e
  let (r, _) ← Simp.main rhs ctx {} { inner with post := outer }
  return (r.expr, ← mkEqSymm (← r.getProof))

def needsLower (env : Environment) (n : Name) : Bool :=
  [``Adder.U256, ``Adder.Bytes32, ``Adder.Word256, ``Adder.Address, ``Adder.Fp,
   ``Adder.CallCtx, ``Bool.and, ``Bool.or, ``Bool.toNat, ``Option.some].contains n ||
  (n != ``Option && variant env n)

end Adder.Read
