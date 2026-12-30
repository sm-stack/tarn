/-
Prepare source declarations before reading. This includes bounded
expansion, frame discovery, ABI adapters and entry lowering.
-/
import Tarn.Surface.Read.Base
import Tarn.Surface.Read.Unroll

namespace Tarn.Read

open Lean Meta Elab Term Command

/-- Whether a constant is of Lean's own modules: nothing there loops with
    `iterate`. -/
def ofLean (env : Environment) (c : Name) : Bool :=
  match env.getModuleIdxFor? c with
  | some idx =>
    let root := (env.header.moduleNames[idx.toNat]!).getRoot
    root == `Init || root == `Lean || root == `Std
  | none => false

/-- The name of `c` unrolled `k` turns at a time. -/
def unrolledName (c : Name) (k : Nat) : Name := c ++ Name.mkSimple s!"by{k}"

/-- `c` with each loop whose step does not read the turns left taken `2 ^ e`
    turns at a time: the definition `c.by<k>`, which is `c` with
    `iterateBy e` in the place of `iterate` at each such loop and each
    definition it names in the place of its own unrolled one; and the
    theorem `c.by<k>.same : @c.by<k> = @c`, by `iterateBy_eq`. None where
    `c` and what it names have no such loop. A function marked `internal`
    stays marked. `seen` is what was found of each definition so far. -/
partial def unroll (e : Nat) (c : Name) : StateT (NameMap (Option Name)) CommandElabM (Option Name) := do
  if let some found := (← get).find? c then return found
  -- A definition that names itself is found once.
  modify (·.insert c none)
  let env ← getEnv
  let .defnInfo info := env.find? c |>.getD (.axiomInfo default) | return none
  if ofLean env c || c == ``iterate || c == ``iterateBy then return none
  let mut subs : NameMap Name := {}
  for used in info.value.getUsedConstants do
    if let some by_ ← unroll e used then subs := subs.insert used by_
  let iterateBy := fun (us : List Level) (args : Array Expr) =>
    mkAppN (mkConst ``iterateBy us) #[args[0]!, mkRawNatLit e, args[1]!, args[2]!, args[3]!]
  let value ← liftCoreM <| Core.transform info.value (post := fun x => do
    if let .const name us := x then
      if let some by_ := subs.find? name then return .done (mkConst by_ us)
    -- A step that is a function of the turns left which does not read them.
    if x.isAppOfArity ``iterate 4 then
      let step := x.appArg!
      if step.isLambda && !step.bindingBody!.hasLooseBVar 0 && !(x.getArg! 1).isRawNatLit then
        return .done (iterateBy x.getAppFn.constLevels! x.getAppArgs)
    return .continue)
  if value == info.value then return none
  let k := 2 ^ e
  let name := unrolledName c k
  unless env.contains name do
    liftCoreM <| addDecl (.defnDecl { info with name, value })
    if plainFn.hasTag env c then
      elabCommand (← `(attribute [internal] $(mkIdent (`_root_ ++ name))))
    let lemmas ← subs.toList.toArray.mapM fun (_, by_) =>
      `(Lean.Parser.Tactic.simpLemma| $(mkIdent (`_root_ ++ by_ ++ `same)):term)
    let (new, old) := (mkIdent (`_root_ ++ name), mkIdent (`_root_ ++ c))
    elabCommand (← `(set_option linter.unusedSimpArgs false in
      theorem $(mkIdent (`_root_ ++ name ++ `same)) : @$new = @$old := by
        delta $new $old
        simp only [Tarn.iterateBy_eq $(quote e) (by decide), $lemmas,*]))
  modify (·.insert c (some name))
  return some name

private theorem wordAddComm (x y : Nat) : wadd x y = wadd y x := by
  unfold wadd
  rw [Nat.add_comm]

private theorem fieldAddComm (x y : Nat) : fadd x y = fadd y x := by
  unfold fadd
  rw [Nat.add_comm]

private theorem modAddComm (m x y : Nat) : Mod.add m x y = Mod.add m y x := by
  unfold Mod.add
  rw [Nat.add_comm]

private theorem wordModAddComm (x y m : Nat) : waddmod x y m = waddmod y x m := by
  unfold waddmod
  rw [Nat.add_comm]

-- Conversion can unfold Nat.add one successor at a time when comparing
-- different heads under a modulus. Orient the source before reification,
-- including inside loop closures. Keep the user's lets and small offsets.
private def addSwap? (e : Expr) (element : Option Expr := none) : Option Expr := do
  let (lemma, i) ←
    if e.isAppOfArity ``wadd 2 then some (``wordAddComm, 0)
    else if e.isAppOfArity ``fadd 2 then some (``fieldAddComm, 0)
    else if e.isAppOfArity ``Mod.add 3 then some (``modAddComm, 1)
    else if e.isAppOfArity ``waddmod 3 then some (``wordModAddComm, 0)
    else if naturalOp e == some ``NOp.add then some (``Nat.add_comm, 4)
    else none
  let x := e.getArg! i
  let y := e.getArg! (i+1)
  _root_.guard (x.hasFVar || x.hasLooseBVars)
  _root_.guard (element == some y || (!y.hasFVar && !y.hasLooseBVars))
  if i == 4 then return mkApp2 (mkConst lemma) x y
  return mkAppN (mkConst lemma) e.getAppArgs

private theorem foldStep {α β : Type} (f g : β → α → β) (init : β) (xs : List α)
    (same : ∀ a x, f a x = g a x) : xs.foldl f init = xs.foldl g init := by
  rw [show f = g from funext fun a => funext (same a)]

private def orientAdds (value : Expr) : MetaM (Expr × Option Expr) := do
  -- Commute the step once, without unrolling a literal fold or comparing
  -- its expanded accumulator against the original fold by conversion.
  let fold (e : Expr) := e.isAppOfArity ``List.foldl 5 && e.appArg!.isAppOf ``List.cons &&
    (e.getArg! 2).isLambda && (e.getArg! 2).bindingBody!.isLambda
  unless (value.find? fun e => (addSwap? e).isSome || fold e).isSome do return (value, none)
  let pre : Simp.Simproc := fun e => do
    unless fold e do return .continue
    let mut xs := e.appArg!
    let mut wide := false
    while xs.isAppOfArity ``List.cons 3 do
      let x := xs.getArg! 1
      if x.hasFVar then return .continue
      let .ok v := ← kernelHead x | return .continue
      let some n := v.rawNatLit? | return .continue
      wide := wide || n ≥ 65536
      xs := xs.appArg!
    unless wide && xs.isAppOf ``List.nil do return .continue
    let step := e.getArg! 2
    let proof? ← lambdaTelescope step fun ys body => do
      unless ys.size == 2 do return none
      let some pr := addSwap? body (some ys[1]!) | return none
      let g ← mkLambdaFVars ys (← inferType pr).appArg!
      return some (← mkAppM ``foldStep #[step, g, e.getArg! 3, e.appArg!, ← mkLambdaFVars ys pr])
    let some proof := proof? | return .continue
    return .done {expr := (← inferType proof).appArg!, proof? := some proof}
  let post : Simp.Simproc := fun e => do
    let some pr := addSwap? e | return .continue
    let y := e.getArg! (if e.isAppOf ``waddmod then 1 else e.getAppNumArgs - 1)
    let .ok v := ← kernelHead y | return .continue
    unless v.rawNatLit?.any (· ≥ 65536) do return .continue
    return .done {expr := (← inferType pr).appArg!, proof? := some pr}
  let ctx ← Simp.mkContext (config := { zeta := false, beta := false, iota := false, proj := false, implicitDefEqProofs := false, maxSteps := 500000 })
  let (r, _) ← Simp.main value ctx {} { pre, post }
  if r.expr == value then return (value, none)
  return (r.expr, some (← mkEqSymm (← r.getProof)))


-- Orient large literals independently of control-flow elaboration. A
-- helper's replacement is justified once and reused by all its callers.
partial def orientLiterals (c : Name) : StateT (NameMap (Option Name)) CommandElabM (Option Name) := do
  if let some found := (← get).find? c then return found
  modify (·.insert c none)
  let env ← getEnv
  let some (.defnInfo info) := env.find? c | return none
  if ofLean env c || c == ``iterate || c == ``iterateBy || c.getPrefix == `Tarn.Core then return none
  let mut subs : Array Name := #[]
  for used in info.value.getUsedConstants do
    if let some by_ ← orientLiterals used then subs := subs.push (by_ ++ `same)
  let (value, link) ← liftTermElabM do
    let mut rules : SimpTheorems := {}
    for n in subs do rules ← rules.addConst n (inv := true)
    if subs.isEmpty then pure (info.value, none)
    else
      let ctx ← Simp.mkContext (config := {zeta := false}) (simpTheorems := #[rules])
      let (r, _) ← Simp.main info.value ctx {} (Simp.mkDefaultMethodsCore #[])
      pure (r.expr, some (← mkEqSymm (← r.getProof)))
  let (oriented, swap) ← liftTermElabM <| orientAdds value
  if oriented == info.value then return none
  let name := c ++ `oriented
  unless (← getEnv).contains name do
    liftCoreM <| addDecl (.defnDecl {info with name, value := oriented})
    if plainFn.hasTag env c then
      elabCommand (← `(attribute [internal] $(mkIdent (`_root_ ++ name))))
    let us := info.levelParams.map mkLevelParam
    let ty ← liftTermElabM <| mkEq (mkConst name us) (mkConst c us)
    let proof ← liftTermElabM do
      let pr ← if let some h := swap then pure h else mkEqRefl value
      if let some h := link then mkEqTrans pr h else pure pr
    liftCoreM <| addDecl (.thmDecl {name := name ++ `same, levelParams := info.levelParams, type := ty, value := proof})
  modify (·.insert c (some name))
  return some name

/-- The functions marked `internal` that `name` reaches, in the order they
    are met: through the definitions it names that are no part of Lean or
    of this library, which the reader would follow. -/
partial def keptBelow (name : Name) : CoreM (Array Name) := do
  let env ← getEnv
  let ours (c : Name) : Bool := plainFn.hasTag env c || match env.getModuleIdxFor? c with
    | some i => ![`Init, `Std, `Lean, `Tarn].contains env.header.moduleNames[i.toNat]!.getRoot
    | none => true
  let rec go (c : Name) (seen : Array Name × Array Name) : Array Name × Array Name := Id.run do
    let mut (met, kept) := seen
    let some (.defnInfo info) := env.find? c | return seen
    for used in info.value.getUsedConstants do
      if met.contains used || !ours used then continue
      met := met.push used
      if plainFn.hasTag env used then kept := kept.push used
      (met, kept) := go used (met, kept)
    return (met, kept)
  return (go name (#[name], #[])).2

/-- The name of `c` with each function whose count has a bound taken by
    cases of the count; and of such a function by cases to `n`, which is
    another for each bound. -/
def uptoName (c : Name) : Name := c ++ `upto
def uptoCasesName (g : Name) (n : Nat) : Name := g ++ Name.mkSimple s!"upto{n}"

/-- A count of more than this is not taken by cases. -/
def uptoMost : Nat := 8

/-- Closes `e ≤ N` where `bound` shows it: what discharges the condition
    of a function taken by cases, at each place it is called. -/
elab "plain_bound" : tactic => Lean.Elab.Tactic.withMainContext do
  let goal ← Lean.Elab.Tactic.getMainGoal
  let type ← instantiateMVars (← goal.getType)
  unless type.isAppOfArity ``LE.le 4 do throwError "plain_bound: no bound to show"
  let (e, n) := (type.appFn!.appArg!, type.appArg!)
  let some (_, b, h) ← bound e | throwError "plain_bound: {e} has no bound the reader knows"
  let within ← mkAppM ``LE.le #[b, n]
  unless (← limited .default (whnfD (← mkDecide within))).isConstOf ``Bool.true do
    throwError "plain_bound: {e} is at most {b}, which is not shown to be at most {n}"
  goal.assign (← mkAppM ``Nat.le_trans #[h, ← mkDecideProof within])

-- Count distinct applications without counting each curried argument
-- as another call. Large literals are expensive even in a short body.
private structure FrameStats where
  size : Nat := 0
  calls : NameMap Nat := {}
  wide : Bool := false
  deriving Inhabited

private def frameStats (body : Expr) : CoreM FrameStats := do
  let stats ← IO.mkRef ({} : FrameStats)
  body.forEach fun e => do
    if let .lit (.natVal v) := e then
      if v ≥ 2^128 then stats.modify fun s => { s with wide := true }
    if e.isApp then
      if let .const c _ := e.appFn! then
        stats.modify fun s =>
          { s with size := s.size + 1
                   calls := s.calls.insert c ((s.calls.find? c).getD 0 + 1) }
  return ← stats.get

private def frameSignature (type : Expr) : MetaM Bool := do
  unless type.isForall || type.isAppOf ``Surface.Pure do return false
  forallTelescope type fun xs result => do
    try
      for x in xs do
        let t ← headForm (← inferType x)
        if t.isForall || t.hasFVar then return false
        unless t.isConstOf ``Call || isContext t do discard <| kindsOf t
      let result := if result.isAppOf ``Surface.Pure then result.appArg! else result
      let t ← headForm result
      if t.isForall || t.hasFVar then return false
      if t.isAppOfArity ``Except 2 then
        unless ← sameTerm (t.getArg! 0) (mkApp (mkConst ``List [0]) (mkConst ``Nat)) do return false
      let fields ← kindsOf (if t.isAppOfArity ``Except 2 then t.appArg! else t)
      return !fields.isEmpty
    catch _ => return false

/-- Select project helpers before lowering, so generated context and lowered
    definitions inherit the same labels as explicitly marked functions. -/
def discoverFrames (entry : Name) : CommandElabM Unit := do
  let env ← getEnv
  let all ← liftCoreM <| reached entry
  let mut callers : NameMap (Array Name) := {}
  let mut stats : NameMap FrameStats := {}
  for n in all do
    let some (.defnInfo d) := env.find? n | continue
    let info ← liftCoreM <| frameStats d.value
    stats := stats.insert n info
    for c in d.value.getUsedConstants do
      callers := callers.insert c (((callers.find? c).getD #[]).push n)
  for n in all do
    if n == entry || (ABI.routes.getState env).any (·.1 == n) || n.isInternal || isPrivateName n || plainFn.hasTag env n ||
        inlineHelper env n || hasSmartUnfoldingDecl env n then continue
    let some (.defnInfo d) := env.find? n | continue
    if !d.levelParams.isEmpty || (← getMatcherInfo? n).isSome then continue
    let some parents := callers.find? n | continue
    let some info := stats.find? n | continue
    let parentSize := fun c => ((stats.find? c).getD {}).size
    let shared := parents.size > 1 || parents.any fun c =>
      (((stats.find? c).getD {}).calls.find? n).getD 0 > 1
    let used := d.value.getUsedConstants
    let table := used.any fun c =>
      stats.contains c && (env.find? c).any (·.type.isAppOf ``Array)
    let helpers := used.filter fun c =>
      stats.contains c && (env.find? c).any (·.type.isForall)
    -- A wrapper that groups calls inside a large caller can reduce
    -- stack pressure even if it is only reached once.
    let indirect := helpers.size ≥ 2 && parents.any fun c => parentSize c ≥ 32
    let array := d.type.getUsedConstants.contains ``Array
    let tuple := d.type.getForallBody.isAppOf ``Prod
    let view := d.type.getForallBody.isAppOf ``Surface.Pure
    let projection := array && tuple
    -- Leave single-use, argument-free entry steps in Main. A table
    -- lookup or an array projection can move much more than its own
    -- expression size suggests. Tuple calls need extra return slots.
    if parents == #[entry] && !d.type.isForall && !table then continue
    if info.size < 17 && !view && !projection && !table then
      if array && !shared then continue
      if tuple && !indirect && info.size < 16 then continue
      if helpers.isEmpty && !(info.wide && info.size ≤ 8) then continue
      if info.size < 13 && !indirect && !shared && !info.wide then continue
      if !indirect && d.type.getUsedConstants.contains ``Call then continue
    -- Avoid outlining both a forwarding wrapper and its implementation.
    if !(info.wide && info.size < 6) && !table &&
        parents.all (fun c => c != entry && parentSize c < 6) then continue
    unless ← liftTermElabM <| frameSignature d.type do
      logInfo m!"auto frames: leaving {n} inline (unsupported frame signature)"
      continue
    elabCommand (← `(attribute [internal] $(mkIdent (`_root_ ++ n))))

/-- Which argument of `c` is the count of a loop in its body, where `c`
    returns a number: a function that may be taken by cases of it. -/
def countOf (c : Name) : MetaM (Option Nat) := do
  let some (.defnInfo info) := (← getEnv).find? c | return none
  lambdaTelescope info.value fun xs body => do
    unless (← headForm (← inferType body)).isConstOf ``Nat do return none
    let some loop := body.find? fun x => x.isAppOfArity ``iterate 4 && xs.contains (x.getArg! 1)
      | return none
    return xs.findIdx? (· == loop.getArg! 1)

/-- For each function marked `internal` that `name` reaches and that loops
    a count given it: which argument that is, and the most it is at every
    place the function is called, where each has a bound and none is past
    `limit`. -/
def countBounds (name : Name) (limit : Nat := uptoMost) : MetaM (NameMap (Nat × Nat)) := do
  let all ← reached name
  let mut counts : NameMap Nat := {}
  for c in all do
    if plainFn.hasTag (← getEnv) c then
      if let some i ← countOf c then counts := counts.insert c i
  if counts.isEmpty then return {}
  let found ← IO.mkRef ({} : NameMap (Option Nat))
  for c in all do
    let some (.defnInfo info) := (← getEnv).find? c | continue
    let at_ := counts
    Meta.forEachExpr info.value fun x => do
      let .const g _ := x.getAppFn | return
      let some i := at_.find? g | return
      -- A function met with fewer arguments is the head of a call met whole.
      unless i < x.getAppNumArgs do return
      let most := (← bound (x.getArg! i)).map (·.1)
      found.modify fun m => m.insert g (match m.find? g, most with
        | none, some v => some v
        | some (some w), some v => some (max v w)
        | _, _ => none)
  let mut out : NameMap (Nat × Nat) := {}
  for (g, most) in (← found.get).toList do
    if let (some n, some i) := (most, counts.find? g) then
      if 1 ≤ n && n ≤ limit then out := out.insert g (i, n)
  return out

/-- `g`, whose argument `i` is the count of a loop, by cases of it from 0
    to `n`, the last with no test: the definition `g.upto<n>`, each case
    the body with the count written, so that its loop is read written out;
    and `g.upto<n>.same`, that while the count is at most `n` it is `g`, by
    `upto_eq`. It stays a function kept as one. -/
def uptoCases (g : Name) (i n : Nat) : CommandElabM Unit := do
  let name := uptoCasesName g n
  if (← getEnv).contains name then return
  let some (.defnInfo info) := (← getEnv).find? g | return
  let us := info.levelParams.map mkLevelParam
  let (value, type, proof) ← liftTermElabM <| lambdaTelescope info.value fun xs body => do
    let count := xs[i]!
    let case (k : Nat) : Expr := body.replaceFVar count (mkNatLit k)
    let mut value := case n
    for j in [0:n] do
      let k := n - 1 - j
      value := mkApp3 (mkConst ``choose) (mkApp2 (mkConst ``weq) count (mkNatLit k)) (case k) value
    -- By hand: the function by cases is not yet declared.
    let eq := mkApp3 (mkConst ``Eq [1]) (mkConst ``Nat) (mkAppN (mkConst name us) xs) (mkAppN (mkConst g us) xs)
    withLocalDeclD `h (← mkAppM ``LE.le #[count, mkNatLit n]) fun h => do
      let by_ := mkApp4 (mkConst ``upto_eq) (mkNatLit n) count (← mkLambdaFVars #[count] body) h
      return (← mkLambdaFVars xs value, ← mkForallFVars (xs.push h) eq, ← mkLambdaFVars (xs.push h) by_)
  liftCoreM <| addDecl (.defnDecl { info with name, value })
  elabCommand (← `(attribute [internal] $(mkIdent (`_root_ ++ name))))
  liftCoreM <| addDecl (.thmDecl { name := name ++ `same, levelParams := info.levelParams, type, value := proof })

/-- `c` with each function of `seen` in the place of the one it is by
    cases, and each definition it names in the place of its own such: the
    definition `c.upto` and `c.upto.same : @c.upto = @c`, each condition
    discharged where the function is called (`plain_bound`). None where
    `c` reaches no such function. -/
partial def upto (c : Name) : StateT (NameMap (Option Name)) CommandElabM (Option Name) := do
  if let some found := (← get).find? c then return found
  modify (·.insert c none)
  let env ← getEnv
  let .defnInfo info := env.find? c |>.getD (.axiomInfo default) | return none
  if ofLean env c then return none
  let mut subs : NameMap Name := {}
  for used in info.value.getUsedConstants do
    if let some by_ ← upto used then subs := subs.insert used by_
  if subs.isEmpty then return none
  let value ← liftCoreM <| Core.transform info.value (post := fun x => do
    if let .const name us := x then
      if let some by_ := subs.find? name then return .done (mkConst by_ us)
    return .continue)
  let name := uptoName c
  unless env.contains name do
    liftCoreM <| addDecl (.defnDecl { info with name, value })
    if plainFn.hasTag env c then
      elabCommand (← `(attribute [internal] $(mkIdent (`_root_ ++ name))))
    let lemmas ← subs.toList.toArray.mapM fun (_, by_) =>
      `(Lean.Parser.Tactic.simpLemma| $(mkIdent (`_root_ ++ by_ ++ `same)):term)
    let (new, old) := (mkIdent (`_root_ ++ name), mkIdent (`_root_ ++ c))
    -- Not put off: a proof that fails is known here, and nothing is declared.
    elabCommand (← `(set_option linter.unusedSimpArgs false in set_option Elab.async false in
      theorem $(mkIdent (`_root_ ++ name ++ `same)) : @$new = @$old := by
        delta $new $old
        simp (disch := plain_bound) only [$lemmas,*]))
  modify (·.insert c (some name))
  return some name

private def contextArg (ty cd : Expr) : Expr :=
  if ty.isConstOf ``ChainCtx then
    mkApp (mkConst ``ChainCtx.mk) (mkApp (mkConst ``Call.chain) cd)
  else mkApp (mkConst ``CallCtx.mk) cd

/-- Project entries may group static ABI words into records. Internal
    records may own arrays too, but a dynamic ABI needs explicit decoding. -/
def sourceEntry (name : Name) : MetaM Name := do
  let env ← getEnv
  let t := (← getConstInfo name).type
  if t.getForallBody.isAppOf ``Surface.Pure || t.getUsedConstants.any (recordType env) then return name ++ `asWords
  if ← forallTelescope t fun xs r => do
      for x in xs do
        let a ← headForm (← inferType x)
        if nominal a || isContext a || a.isAppOf ``Prod then return true
      let r ← headForm r
      if r.isAppOf ``Except then return !(← headForm r.appArg!).isAppOf ``List
      return nominal r || r.isConstOf ``Bool then
    return name ++ `asWords
  return name

/-- Encode a static result in constructor order. Each casesOn projects
    one word. Unused payload slots are zero, including for empty cases.
    Unlike the loop encoder, this needs no Inhabited payload instance. -/
partial def encodeStatic (s : Expr) : MetaM (Array Expr) := do
  let t ← headForm (← inferType s)
  if t.isConstOf ``Unit || t.isConstOf ``PUnit then return #[]
  if t.isConstOf ``Nat || t.isConstOf ``Bool || nominal t then return ← encodeFields s
  if t.isAppOf ``Prod then
    return (← encodeStatic (mkProj ``Prod 0 s)) ++ (← encodeStatic (mkProj ``Prod 1 s))
  if let some (_,fields) ← recordFields? t then
    return (← (Array.range fields.size).mapM fun i => encodeStatic (mkProj t.getAppFn.constName! i s)).flatten
  let some n := t.getAppFn.constName? | throwError "expected a static ABI type, got {t}"
  if n == `Tarn.Prelude.BytesSlice || n == `Tarn.Prelude.ArraySlice then
    return #[mkProj n 0 s, mkProj n 1 s]
  unless variant (← getEnv) n do
    throwError "a record at the ABI boundary needs Word fields. Decode arrays inside the entry from Call"
  let ctors := (← getConstInfoInduct n).ctors.toArray
  let us := t.getAppFn.constLevels!
  let mut width := 1
  let mut alts := #[]
  for i in [:ctors.size] do
    let ty ← instantiateForall (← inferType (mkConst ctors[i]! us)) t.getAppArgs
    let (values, zero) ← forallTelescope ty fun fields _ => do
      let mut values := #[mkRawNatLit i]
      for f in fields do
        if (← inferType f).hasAnyFVar (fun id => fields.any (·.fvarId! == id)) then
          throwError "dependent payload in {n} has no fixed layout"
        values := values ++ (← encodeStatic f)
      return (← values.mapM (mkLambdaFVars fields ·), ← mkLambdaFVars fields (mkRawNatLit 0))
    width := max width values.size
    alts := alts.push (values, zero)
  let motive := mkLambda `item .default t (mkConst ``Nat)
  let cases := mkAppN (mkConst (n ++ `casesOn) (1 :: us)) t.getAppArgs
  return (Array.range width).map fun j =>
    mkAppN (mkApp2 cases motive s) (alts.map fun (values,zero) => values[j]?.getD zero)

def staticWords (t : Expr) : MetaM Nat :=
  withLocalDeclD `result t fun x => do return (← encodeStatic x).size

-- Collect the bounds while traversing products and records. Even an unused
-- argument must be canonical before the handler can run.
private partial def decodeStatic (cd t : Expr) (offset : Nat) :
    StateT (Array (Expr × Expr)) MetaM Expr := do
  let t ← headForm t
  let word := mkApp2 (mkConst ``Call.word) cd (mkRawNatLit offset)
  if t.isConstOf ``Nat then return word
  if t.isAppOf ``Prod then
    let a := t.getArg! 0
    return mkApp4 (mkConst ``Prod.mk [0,0]) a t.appArg! (← decodeStatic cd a offset)
      (← decodeStatic cd t.appArg! (offset + 32 * (← staticWords a)))
  if t.isAppOf ``Word256 then return mkApp3 (mkConst ``Word256.read) t.appArg! cd (mkRawNatLit offset)
  if t.isAppOf ``IntN then
    let bits ← ABI.intWidth t
    if bits < 256 then
      let biased := mkApp2 (mkConst ``wadd) (mkRawNatLit (1 <<< (bits - 1))) word
      modify (·.push (biased, mkRawNatLit (1 <<< bits)))
    return mkApp3 (mkConst ``IntN.read) t.appArg! cd (mkRawNatLit offset)
  if t.isConstOf ``Address then
    modify (·.push (word, mkRawNatLit (2^160)))
    return mkApp (mkConst ``Address.ofWord) word
  if t.isAppOf ``Fp then
    modify (·.push (word, t.appArg!))
    return ← mkAppOptM ``Fp.ofWord #[some t.appArg!,none,some word]
  let some (ctor, fields) ← recordFields? t | throwError "unsupported static parameter {t}"
  let mut pos := offset
  let mut args := #[]
  for field in fields do
    args := args.push (← decodeStatic cd field pos)
    pos := pos + 32 * (← staticWords field)
  return mkAppN (mkConst ctor) args

def coreView (d : ConstantInfo) : Bool :=
  d.type.getForallBody.isAppOf ``Surface.Pure &&
    d.value?.any fun v => v.getUsedConstants.any fun c =>
      c == ``Surface.StdDo.run || c.getPrefix == `Tarn.Core

private def wordEntry (name : Name) : TermElabM Expr :=
  withLocalDeclD `cd (Lean.mkConst ``Call) fun cd => do
    let mut app := Lean.mkConst name
    let mut ty := (← getConstInfo name).type
    let mut offset := 4
    let mut checks := #[]
    while ty.isForall do
      let t ← headForm ty.bindingDomain!
      let arg ← if t.isConstOf ``Call then pure cd
        else if isContext t then pure (contextArg t cd)
        else do
          let (arg, more) ← (decodeStatic cd t offset).run checks
          checks := more
          pure arg
      unless t.isConstOf ``Call || isContext t do offset := offset + 32 * (← staticWords t)
      app := mkApp app arg
      ty := ty.bindingBody!.instantiate1 arg
    let view := ty.isAppOf ``Surface.Pure
    if view then
      app := mkApp app cd
      ty ← inferType app
    let t ← headForm ty
    let may := t.isAppOfArity ``Except 2
    let result ← if may then headForm t.appArg! else pure t
    if !result.isAppOf ``List && !result.isConstOf ``Outcome then
      let words (x : Expr) := do mkListLit (Lean.mkConst ``Nat) (← encodeStatic x).toList
      if may then
        let m := t.appFn!
        let k ← withLocalDeclD `result result fun x => do
          let out ← mkAppOptM ``_root_.Pure.pure #[some m, none, none, some (← words x)]
          mkLambdaFVars #[x] out
        app ← if coreView (← getConstInfo name) then mkAppM ``Except.bind #[app,k]
          else mkAppOptM ``Bind.bind #[some m, none, none, none, some app, some k]
      else
        app ← withLetDecl `result result app fun x => do mkLetFVars #[x] (← words x)
    if !checks.isEmpty then
      let m := mkApp (mkConst ``Except [0,0]) (mkApp (mkConst ``List [0]) (mkConst ``Nat))
      if !may && !result.isConstOf ``Outcome then
        app ← mkAppOptM ``_root_.Pure.pure #[some m, none, none, some app]
      for (word,bound) in checks.reverse do
        if result.isConstOf ``Outcome then
          let valid := mkApp2 (mkConst ``wlt) word bound
          app ← mkAppM ``Outcome.require #[valid, ← mkListLit (mkConst ``Nat) [], app]
        else
          let check := mkApp2 (mkConst ``Prelude.checkedWord) word bound
          let k := mkLambda `_ .default (mkConst ``Nat) app
          app ← if coreView (← getConstInfo name) then mkAppM ``Except.bind #[check,k]
            else mkAppOptM ``Bind.bind #[some m, none, none, none, some check, some k]
    mkLambdaFVars #[cd] app

elab "word_entry% " f:ident : term => do
  let name ← realizeGlobalConstNoOverloadWithInfo f
  try wordEntry name
  catch e => throw (← located #[name] e)

private theorem selectNonzero (x a b : Nat) :
    choose (weq (weq x 0) 0) a b = choose x a b := by
  by_cases h : x = 0 <;> simp [choose, weq, h]

/-- A check-only frame needs one result for the kernel call witness.
    The caller discards it, preserving the exact exception. -/
private theorem unitWitness (x : May Unit) :
    x = (do let _ ← (do let _ ← x; pure (0 : Nat) : May Nat); pure ()) := by
  cases x <;> rfl

private def witnessFrame (n : Name) : CommandElabM (Option Name) := do
  let .defnInfo info ← getConstInfo n | return none
  let name := n ++ `witness
  let link := name ++ `same
  if (← getEnv).contains link then return some link
  let some (type,value,ty,pf) ← liftTermElabM (forallTelescope info.type fun xs result => do
    let result ← headForm result
    unless ← sameTerm result (mkApp (mkConst ``May [0]) (mkConst ``Unit)) do return none
    let lhs := mkAppN (mkConst n) xs
    let h := mkApp (mkConst ``unitWitness) lhs
    let rhs ← eqRhs h
    let call := rhs.getArg! 4
    let packed := call.replace fun x => if x == lhs then some (info.value.beta xs) else none
    let value ← mkLambdaFVars xs packed
    let rhs := mkApp2 rhs.appFn!.appFn! (mkAppN (mkConst name) xs) rhs.appArg!
    let ty ← mkForallFVars xs (mkApp3 (mkConst ``Eq [1]) result lhs rhs)
    return some (← inferType value, value, ty, ← mkLambdaFVars xs h)) | return none
  liftCoreM <| addDecl (.defnDecl {info with name,type,value})
  elabCommand (← `(attribute [internal] $(mkIdent (`_root_ ++ name))))
  liftCoreM <| addDecl (.thmDecl {name := link,levelParams := [],type := ty,value := pf})
  return some link

-- The specialized dispatcher has the old, first-order shape. Only use
-- it when export supplied the kernel-checked equality to this entry.
def specialization (env : Environment) (source : Name) : Name :=
  let spec := source ++ `specialized
  if (env.find? (spec ++ `same)).any fun d =>
      d.type.eq?.any fun (_, lhs, rhs) => lhs.isConstOf spec && rhs.isConstOf source
  then spec else source

/-- Proof-producing normalization precedes ordinary counting and unrolling.
    Skip the pass when no definition needs normalization. -/
def lowerEntry (source : Name) : CommandElabM (Option Name) := do
  let env ← getEnv
  let spec := specialization env source
  let all ← liftCoreM <| reached spec
  let mut inline : NameSet := {}
  let mut standard : NameSet := {}
  let isView (t : Expr) := t.getForallBody.isAppOf ``Surface.Pure
  for n in all.reverse do
    let some (.defnInfo info) := env.find? n | continue
    let used := info.value.getUsedConstants
    -- A refined or ABI-wrapped entry can inline a Pure into Call → May α.
    -- The run marker survives even when the result type no longer says Pure.
    if used.contains ``Surface.StdDo.run ||
        used.contains ``Surface.StdDo.Explicit.rangeMay || used.contains ``Surface.StdDo.Explicit.rangeId then
      inline := inline.insert n
      standard := standard.insert n
    let checkOnly := plainFn.hasTag env n && info.type.getForallBody.isAppOf ``May &&
      info.type.getForallBody.appArg!.isConstOf ``Unit
    if checkOnly || isView info.type || (used.contains ``Bool.not && raises env info.value &&
        (used.contains ``BEq.beq || used.contains ``bne)) then
      inline := inline.insert n
      continue
    -- An explicit frame encodes Option.some during argument/return
    -- flattening. Leave other normalization triggers intact.
    let taggedFrame := plainFn.hasTag env n && tarn.scalarFrames.get (← getOptions) &&
      info.type.getUsedConstants.contains ``Option
    if (← getMatcherInfo? n).isSome then continue
    if used.any fun c => inline.contains c || (needsLower env c && !(taggedFrame && c == ``Option.some)) then
      inline := inline.insert n
  -- A shared dependency can be visited before a second caller in the
  -- traversal. Propagate normalization to those callers as well.
  let mut changed := true
  while changed do
    changed := false
    for n in all.reverse do
      if inline.contains n then continue
      let some (.defnInfo info) := env.find? n | continue
      let used := info.value.getUsedConstants
      if used.any inline.contains && (← getMatcherInfo? n).isNone then
        inline := inline.insert n
        changed := true
  unless inline.contains spec do return if spec == source then none else some spec
  -- `tarn.unroll`: the exponent, and the loops taken so.
  let k := tarn.unroll.get (← getOptions)
  let e := k.log2
  unless 2 ^ e == k && e < 256 do throwError "tarn.unroll expects a power of two below 2^256"
  let mut grouped := 0
  -- Specialize implicit contexts to the single runtime call before frame
  -- discovery. Pure frames using Surface operators also need their own
  -- proof, or normalization inlines them into every caller.
  -- Prove each replacement once, in dependency order.
  let mut links : Array Name := #[]
  let mut pending := all.filter fun n => plainFn.hasTag env n &&
    (env.find? n).any fun info => isView info.type || (info.type.isForall &&
      (isContext info.type.bindingDomain! || inline.contains n))
  let frames := !pending.isEmpty
  if frames then
    links := #[``selectNonzero]
  -- Keep parameterized helpers named so enter binds each argument once.
  -- Rewriting a call with the lambda equation would duplicate its arguments.
  for n in standard do
    if pending.contains n then continue
    -- The ABI wrapper must see the entry body to lower result encoders.
    let entry := n == sourceName source || (ABI.routes.getState env).any (·.1 == n)
    if !entry && (← getConstInfo n).type.isForall then
      pending := pending.push n
    else
      inline := inline.erase n
      links := links.push (← StdDo.equation n)
  let mut reachedNames : NameMap (Array Name) := {}
  for n in pending do reachedNames := reachedNames.insert n (← liftCoreM <| reached n)
  while !pending.isEmpty do
    let some n := pending.find? (fun n => ((reachedNames.find? n).getD #[]).all fun m =>
      m == n || !pending.contains m) | throwError "recursive context helper"
    pending := pending.erase n
    inline := inline.erase n
    let frame := plainFn.hasTag env n
    let name := n ++ (if frame then `withCall else `stdDef)
    let link := name ++ `same
    if !(← getEnv).contains name then
      let .defnInfo helper ← getConstInfo n | unreachable!
      let ctx := frame && helper.type.isForall && isContext helper.type.bindingDomain!
      let view := isView helper.type
      let mut rules := links
      if standard.contains n then rules := rules.push (← StdDo.equation n)
      let (value,proof) ← liftTermElabM do
        -- Keep a Core Pure partially applied through simplification. An
        -- eta-expanded call can force conversion of a whole closed loop
        -- when checking the equality with the original helper.
        let rhs ← if standard.contains n then pure (Lean.mkConst n)
          else if view then pure helper.value
          else if ctx then
            withLocalDeclD `cd (mkConst ``Call) fun cd =>
              mkLambdaFVars #[cd] (helper.value.beta #[contextArg helper.type.bindingDomain! cd])
          else pure helper.value
        lowerValue rhs inline rules true
      let (value,proof,taken) ← liftTermElabM <| Unroll.taken e value proof
      grouped := grouped + taken
      -- Frame discovery still needs the explicit Call → May signature.
      let type ← liftTermElabM do
        if view then
          forallTelescope helper.type fun xs t => do mkForallFVars xs (← headForm t)
        else inferType value
      liftCoreM <| addDecl (.defnDecl {helper with name, type, value})
      if frame then elabCommand (← `(attribute [internal] $(mkIdent (`_root_ ++ name))))
      let (type,pr) ← liftTermElabM do
        unless ctx do
          let type ← mkEq (mkConst n) (mkConst name)
          return (type, ← mkEqSymm proof)
        withLocalDeclD `cd (mkConst ``Call) fun cd => do
          let lhs := mkApp (mkConst n) (contextArg helper.type.bindingDomain! cd)
          let type ← mkForallFVars #[cd] (← mkEq lhs (mkApp (mkConst name) cd))
          let pr ← mkLambdaFVars #[cd] (← mkCongrFun (← mkEqSymm proof) cd)
          return (type,pr)
      liftCoreM <| addDecl (.thmDecl {name := link, levelParams := [], type, value := pr})
    links := links.push link
    if frame then
      if let some witness ← witnessFrame name then links := links.push witness
  let .defnInfo info ← getConstInfo spec | return none
  -- Retain let bindings across frame boundaries and in Pure programs.
  -- Keep computed array lengths shared with the corresponding loop bound.
  -- Equations for inline range notation are not shared frames. Preserve
  -- the scalar ABI path's zeta reduction even when it calls a May loop.
  let dispatcher := (ABI.routes.getState env).any fun route => all.contains route.1
  let arrayResult := standard.any fun n => (env.find? n).any fun d =>
    d.type.getForallBody.getUsedConstants.contains ``Array
  let share := (!standard.isEmpty && (frames || arrayResult || !dispatcher)) ||
    all.any fun n => (env.find? n).any fun d =>
    d.value?.any fun v => v.getUsedConstants.any fun c =>
      c == ``Surface.StdDo.run || c.getPrefix == `Tarn.Core && (frames || c != ``Core.rangeMay)
  let body := if standard.contains spec then Lean.mkConst spec else info.value
  let (value,proof) ← liftTermElabM <| lowerValue body inline links share
  let (value,proof,taken) ← liftTermElabM <| Unroll.taken e value proof
  grouped := grouped + taken
  if k != 1 && grouped == 0 && all.any (fun n => (env.find? n).any (isView ·.type)) then throwError Unroll.noLoop k
  if value == info.value then return if spec == source then none else some spec
  let proof ← if spec == source then pure proof else
    liftTermElabM <| mkEqTrans proof (mkConst (spec ++ `same))
  let name := source ++ `lowered
  liftCoreM <| addDecl (.defnDecl {info with name, value})
  let type ← liftTermElabM <| mkEq (mkConst name) (mkConst source)
  liftCoreM <| addDecl (.thmDecl {name := name ++ `same, levelParams := [], type, value := proof})
  return some name

/-- Expose a named, saturated action without reducing its monad instance.
    In particular, preserve the bind spine and the arms of a tail call. -/
def actionBody? (monad : Name) (e : Expr) : MetaM (Option Expr) := do
  let .const n [] := e.getAppFn | return none
  let some (.defnInfo info) := (← getEnv).find? n | return none
  unless info.type.getForallBody.isAppOf monad && info.type.getNumHeadForalls == e.getAppNumArgs do
    return none
  return some (info.value.beta e.getAppArgs)

end Tarn.Read
