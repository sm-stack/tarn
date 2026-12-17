/-
Finish symbolic reading, order callees and expose the program and frame reifiers.
-/
import Adder.Surface.Read.Reify
import Adder.Surface.ApPass

namespace Adder.Read

open Lean Meta Elab Term Command

register_option adder.directJoins : Bool := {
  defValue := false
  descr := "Keep native array joins instead of lowering conditional effects to guarded loops"
}

/-- Keep calldata-independent functions ahead of functions which inspect
    the transaction. A non-leaf satellite requires a closed prefix. Both
    groups retain the dependency order established by the reader. -/
private def orderClosed (body : Expr) : ReadM Expr := do
  let fs := (← get).afns
  let mut localOnly : Array Bool := #[]
  for (_,_,_,e) in fs do
    let needs := localOnly
    let hit := e.find? fun x =>
      x.isConstOf ``E.read || x.isConstOf ``E.arg || x.isConstOf ``E.size ||
      x.isConstOf ``E.value || x.isConstOf ``WOp.dhash || x.isConstOf ``WOp.bpre || x.isConstOf ``WOp.pre || x.isConstOf ``WOp.apre ||
      (x.isAppOfArity ``Ap.call 5 && needs[(x.getArg! 0).rawNatLit?.getD fs.size]?.getD true)
    localOnly := localOnly.push hit.isSome
  let ids := Array.range fs.size
  let order := ids.filter (!localOnly[·]!) ++ ids.filter (localOnly[·]!)
  if order == ids then return body
  let rename (e : Expr) := e.replace fun x => do
    _root_.guard (x.isAppOfArity ``Ap.call 1)
    return mkApp x.getAppFn (mkRawNatLit (order.idxOf (← x.appArg!.rawNatLit?)))
  let reordered := order.map fun i =>
    let (c,pk,rk,e) := fs[i]!
    (c,pk,rk,rename e)
  modify fun s => {s with afns := reordered}
  return rename body

abbrev ArrayFrames := Array (Name × Array Bool × Array Bool × Expr)

/-- A single reading supplies the source link, the frame signatures and
    the scheduler. Slot markers survive until each literal is emitted. -/
structure Program where
  value : Expr
  frames : ArrayFrames
  scalar : Array (Name × Nat)

private def plainSlots (e : Expr) := e.replace fun x => (varNo? x).map mkRawNatLit

def Program.literal (p : Program) (lower direct : Bool) : MetaM Expr := do
  let kinds := mkApp (mkConst ``List [0]) (mkConst ``Bool)
  let fnType := mkApp2 (mkConst ``Prod [0, 0]) kinds (mkConst ``Ap)
  let fns ← p.frames.mapM fun (_, pk, _, fn) => do
    return mkApp4 (mkConst ``Prod.mk [0, 0]) kinds (mkConst ``Ap) (← kindsLit pk) fn
  let raw := plainSlots (← mkListLit fnType fns.toList)
  let entry := plainSlots p.value.appArg!
  let fnList := if lower then mkApp2 (mkConst ``Ap.scheduleFns) (bool direct) raw else raw
  let body := if lower then mkApp4 (mkConst ``Ap.schedule) (bool direct)
    (mkApp (mkConst ``Ap.effectsOf) fnList) (mkRawNatLit 0) entry else entry
  let listType := mkApp (mkConst ``List [0]) fnType
  return mkApp4 (mkConst ``Prod.mk [0, 0]) (mkConst ``Nat) (mkApp2 (mkConst ``Prod [0, 0]) listType (mkConst ``Ap))
    (p.value.getArg! 2)
    (mkApp4 (mkConst ``Prod.mk [0, 0]) listType (mkConst ``Ap) fnList body)

/-- Read a function returning `May`. Keep slot markers for the driver,
    or emit the requested literal directly for a public reifier. -/
def readMay (name : Name) (call : Expr) (lower : Bool) (marked := false) : ReadM Expr := do
  let v ← head #[] call
  let v ← if v.hasExprMVar then pure v else headForm v
  let v ← if (← get).arr && v.isAppOfArity ``Except.error 3 then do
    let some data ← thrown v | refuse v "expected a revert payload"
    let zero := mkApp (mkConst ``E.num) (mkRawNatLit 0)
    let always := mkApp2 (mkConst ``Cnd.eq) zero zero
    modify fun s => { s with items := s.items.push (.throwIf always data) }
    -- The unconditional requirement makes this return unreachable.
    pure (mkApp3 (mkConst ``Except.ok [0,0]) (v.getArg! 0) (v.getArg! 1)
      (← mkListLit (mkConst ``Nat) []))
  else pure v
  unless v.isAppOfArity ``Except.ok 3 do
    refuse v "a function that returns `May` ends in the numbers it returns"
  if (← get).arr then
    -- Of a function that keeps arrays: its modulus, the functions it
    -- calls, each the kinds of its parameters and its body, and its `Ap`.
    let outs := (← items (← head #[] v.appArg!)).toArray.map valW
    let body ← assembleAp (← get).items 0 (← apRet outs)
    let body ← if adder.closedFrames.get (← getOptions) then orderClosed body else pure body
    let value := mkApp4 (mkConst ``Prod.mk [0,0]) (mkConst ``Nat) (mkConst ``Ap)
      (mkRawNatLit ((← get).modulus.getD P)) body
    if marked then return value
    return ← Program.literal ⟨value, (← get).afns, #[]⟩ lower (adder.directJoins.get (← getOptions))
  let body ← assembleDp (← get).items (← items (← head #[] v.appArg!))
  let m := (← get).modulus.getD P
  for c in (← get).residues do
    unless c < m do
      throwError "the reader cannot read a loop: its state holds the number {c}, which is not below the modulus {m}"
  let nat := Lean.mkConst ``Nat
  let fnType := mkApp2 (mkConst ``Prod [0, 0]) nat (mkApp2 (mkConst ``Prod [0, 0]) nat (mkConst ``Prog))
  let fns := (← get).fns.toList.map fun (_, idx, k, _, fnBody) =>
    mkApp4 (mkConst ``Prod.mk [0, 0]) nat (mkApp2 (mkConst ``Prod [0, 0]) nat (mkConst ``Prog)) (mkRawNatLit idx)
      (mkApp4 (mkConst ``Prod.mk [0, 0]) nat (mkConst ``Prog) (mkRawNatLit k) fnBody)
  let fns ← mkListLit fnType fns
  -- The first of Nat's operations no bound holds to a word.
  let unfit := mkAppN (mkConst ``Dp.unfit) #[mkConst ``Bool.true, body, mkApp (Lean.mkConst ``Trie.nil) nat,
    mkApp (mkConst ``List.nil [0]) (mkApp2 (mkConst ``Prod [0, 0]) (mkConst ``E) (mkConst ``E)), mkRawNatLit 0]
  let found ← try closed (Option Nat) unfit
    catch e => throwError "the reader could not run `Dp.unfit` on the body of {name}: {e.toMessageData}"
  if let some d := found then
    let (shown,path,op) := ((← get).natural.find? (·.1 == d)).map (·.2) |>.getD (s!"binding {d}",(← get).path,.anonymous)
    let site ← arithmeticSite path op
    inSource path <| throwError "{site}the reader cannot read `{shown}` in {name}: no bound says it is the word's operation. {""
      }A sum or a product must be below 2^256 by what bounds its operands, and what is subtracted from must be: {""
      }bound them with a requirement before it (`if x ≥ 2 ^ 64 then throw ...`), or write `wadd`, `wmul`, `wsub`"
  let listType := mkApp (mkConst ``List [0]) fnType
  return mkApp4 (mkConst ``Prod.mk [0, 0]) nat (mkApp2 (mkConst ``Prod [0, 0]) listType (mkConst ``Dp)) (mkRawNatLit m)
    (mkApp4 (mkConst ``Prod.mk [0, 0]) listType (mkConst ``Dp) fns body)

-- With no requested schedule, keep markers for reuse by the driver.
private def readBody (name : Name) (placed : Bool) (place : Array Name) (arr : Bool)
    (lower : Option Bool) : MetaM Program := do
  let (call, arity, kind) ← signature name
  let read : ReadM Expr := do
    modify fun s => { s with placed := placed, place := place, may := kind == .may, arr := arr }
    let mut params := #[]
    if call then
      let given ← mkFreshExprMVar (mkConst ``Call) .syntheticOpaque
      modify fun s => { s with call := some given }
      params := #[given]
    let binders ← forallTelescope (← getConstInfo name).type fun xs _ => xs.mapM fun x => x.fvarId!.getUserName
    for i in [:arity] do
      let arg := mkApp (mkConst ``E.arg) (mkRawNatLit (4 + 32 * i))
      -- In a `do` function an argument is a variable: a requirement bounds one.
      let x ← if kind == .may then do
          let d := (← get).depth
          modify fun s => { s with items := s.items.push (.bind arg), depth := d + 1 }
          newAtom (mkApp (mkConst ``E.var) (mkRawNatLit d)) false
        else newAtom arg false
      if arr then modify fun s => { s with inputs := s.inputs.push arg }
      called x binders[params.size]!
      params := params.push x
    let call := mkAppN (mkConst name) params
    if kind == .may then return ← readMay name call (lower.getD false) (marked := lower.isNone)
    let last ← match kind with
      | .number => pure (mkApp (mkConst ``Prog.ret) (← mkListLit (mkConst ``E) [(← nat #[] call).1]))
      | .list => pure (mkApp (mkConst ``Prog.ret) (← mkListLit (mkConst ``E) (← items (← head #[] call))))
      | .outcome | .may => side #[] call
    let mut prog ← assembleOnto (← get).items last
    -- The functions first, each after those it calls.
    for (_, idx, k, _, body) in (← get).fns.reverse do
      prog := mkApp4 (mkConst ``Prog.fn) (mkRawNatLit idx) (mkRawNatLit k) body prog
    let m := (← get).modulus.getD P
    for c in (← get).residues do
      unless c < m do
        throwError "the reader cannot read a loop: its state holds the number {c}, which is not below the modulus {m}"
    return mkApp4 (mkConst ``Prod.mk [.zero, .zero]) (mkConst ``Nat) (mkConst ``Prog) (mkRawNatLit m) prog
  let (prog, st) ← read.run {path := #[sourceName name]}
  return ⟨prog, st.afns, st.fns.map fun (n,i,_,_,_) => (n,i)⟩

/-- Read once. The driver needs marked slots. Term reifiers request
    either the plain literal (some false) or a schedule (some true). -/
def readProgram (name : Name) (placed := false) (place : Array Name := #[]) (arr := false)
    (lower : Option Bool := none) :
    MetaM Program := do
  try readBody name placed place arr lower
  catch e => throw (← located #[sourceName name] e)

def readFunction (name : Name) (placed : Bool := false) (place : Array Name := #[]) (arr : Bool := false) (lower : Bool := false) :
    MetaM Expr := do
  checkControl name
  return (← readProgram name placed place arr (some lower)).value

elab "reify% " f:ident : term => do
  readFunction (← realizeGlobalConstNoOverloadWithInfo f)

/-- The same for a function that returns `May`: its modulus, the functions
    it calls and its `Dp`. -/
elab "reify_may% " f:ident : term => do
  readFunction (← realizeGlobalConstNoOverloadWithInfo f)

elab "reify_may_placed% " f:ident : term => do
  readFunction (← realizeGlobalConstNoOverloadWithInfo f) true

/-- The same for a function that keeps arrays: its modulus, the functions
    it calls and its `Ap` (`DoArr.lean`). -/
elab "reify_arr% " f:ident : term => do
  readFunction (← realizeGlobalConstNoOverloadWithInfo f) (arr := true)

/-- Frame names in the same order as the initial array export. Use this
    on the lowered function before applying a placement plan. -/
elab "frame_names% " f:ident : term => do
  let frames := (← readProgram (← realizeGlobalConstNoOverloadWithInfo f) (arr := true)).frames
  return mkStrLit (String.intercalate "\n" (frames.toList.map fun e => e.1.toString))

-- Scalar functions and their loops share a numbering space. Preserve
-- holes so a function's name stays aligned with the plan's FN number.
elab "scalar_frame_names% " f:ident : term => do
  let frames := (← readProgram (← realizeGlobalConstNoOverloadWithInfo f)).scalar
  let mut names := #[]
  for (c, i) in frames do
    while names.size < i do names := names.push "-"
    names := names.push c.toString
  return mkStrLit (String.intercalate "\n" names.toList)

elab "scheduled% " f:ident : term => do
  let x ← readFunction (← realizeGlobalConstNoOverloadWithInfo f) (arr := true) (lower := true)
  return x.appArg!

/-- The same with every function written out where it is called. -/
elab "reify_placed% " f:ident : term => do
  readFunction (← realizeGlobalConstNoOverloadWithInfo f) true

/-- The same with the functions named written out where they are called,
    and each other one kept. -/
elab "reify_placing% " f:ident gs:ident* : term => do
  readFunction (← realizeGlobalConstNoOverloadWithInfo f) false
    (← gs.mapM fun g => realizeGlobalConstNoOverloadWithInfo g)

/-- Apply the frame numbers printed by `adder cascade-plan` to the
    original scalar export. Resolve all numbers before expanding any
    call, since expansion can change subsequent body numbers. -/
elab "reify_plan% " f:ident ids:num* : term => do
  let name ← realizeGlobalConstNoOverloadWithInfo f
  let frames := (← readProgram name).scalar
  let names ← ids.mapM fun id => do
    let some (n,_) := frames.find? (fun entry => some entry.2 == id.isNatLit?)
      | throwErrorAt id "no scalar frame with this number in the original export"
    pure n
  readFunction name false names

end Adder.Read
