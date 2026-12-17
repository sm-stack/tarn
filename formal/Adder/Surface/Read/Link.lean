/-
Link source terms to interpreter runs, then justify the selected schedule
and its frame table.
-/
import Adder.Surface.Read.Program
import Adder.Surface.Read.Transform

namespace Adder.Read

open Lean Meta Elab Term Command

register_option adder.kernelSeconds : Nat := {
  defValue := 120
  descr := "how long Lean's kernel may take over one equation of `kernel_rfl` before it is given up"
}

/-- Bound the time for checking a single source equation, including user
    definitions whose reduction cost is unknown to the reader. -/
def addWithin (decl : Declaration) : CoreM (Option Exception) := do
  let seconds := adder.kernelSeconds.get (← getOptions)
  let late ← IO.CancelToken.new
  let watch ← IO.asTask (prio := .dedicated) do
    for _ in [0:10 * seconds] do
      if ← IO.checkCanceled then return
      IO.sleep 100
    late.set
  let check : CoreM Unit :=
    withOptions (Elab.async.set · false) <| withReader (fun ctx => { ctx with cancelTk? := some late }) <| addDecl decl
  try
    -- An interruption is no error `try` catches in `CoreM`: it is caught one monad down.
    let caught : CoreM (Option Exception) := fun ctx state =>
      tryCatch (check ctx state *> pure none) (fun e => pure (some e))
    if let some e ← caught then
        unless ← late.isSet do return some e
        throwError "Lean's kernel did not finish an equation in {seconds} s {""
          }(`set_option adder.kernelSeconds`). Try splitting the function into smaller `plain_fn` helpers."
    return none
  finally
    IO.cancel watch

theorem hashSuffix (cd : Call) (x n y : Nat) :
    keccakBytes cd (wordBytes x ++ lowBytes n y) =
      keccakOf cd [(x, 0, 32), (y, 32 - n, min 32 n)] := by
  unfold keccakBytes
  rw [bytes_mod]
  · have len (w : Nat) : (wordBytes w).length = 32 := by simp [wordBytes]
    have h : ((wordBytes y).drop (32 - n)).length ≤ min 32 n := by
      rw [List.length_drop, len]; omega
    simp [keccakOf, Call.hashParts, cutBytes, lowBytes, W,
      List.take_of_length_le h, List.take_of_length_le (Nat.le_of_eq (len x))]
  · intro b hb
    rcases List.mem_append.mp hb with h | h
    · exact wordBytes_mod x b h
    · exact wordBytes_mod y b (List.mem_of_mem_drop h)

theorem arrayIf {α β : Type} (p : Prop) [Decidable p] (a b : Array β) (k : Array β → α) :
    k (if p then a else b) = (if p then k a else k b) := by
  split <;> rfl

theorem idBind {α β : Type} (x : Id α) (k : α → Id β) : x >>= k = k x := rfl

theorem pureStepIf {σ : Type} (p : Prop) [Decidable p] (a b : ForInStep σ) :
    (pure (if p then a else b) : May _) = (if p then pure a else pure b) := by
  split <;> rfl

theorem testNot (p : Prop) [Decidable p] {α : Type} (a b : α) :
    (if (!decide p) = true then a else b) = (if ¬p then a else b) := by
  by_cases h : p <;> simp [h]

theorem runId {α : Type} (x : Id α) : Id.run x = x := rfl
theorem pureId {α : Type} (x : α) : (pure x : Id α) = x := rfl

theorem matchCall {α : Type} (x : Option Nat) (f : Option Nat → α) :
    f x = if Kernel.projectCall true x = 0 then f none else f (some (Kernel.projectCall false x)) := by
  cases x <;> rfl

theorem preWordAt_eq (cd : Call) (p : Precompile) (input : List Nat) (lane : Nat)
    (h : 1 ≤ lane ∧ lane ≤ 8) :
    Precompiles.preWordAt cd p input lane = Kernel.preAt cd p input lane := by
  rw [Precompiles.preWordAt, ite_eq_left h]
  cases lane with
  | zero => omega
  | succ k => rfl

theorem matchLane {α : Type} (cd : Call) (p : Precompile) (input : List Nat) (lane : Nat)
    (f : Option Nat → α) :
    f (Kernel.preAt cd p input lane) = if Kernel.projectCall true (precompileWord cd p input) = 0
      then f none else f (some (Kernel.projectCall false (Kernel.preAt cd p input lane))) := by
  have eq : Kernel.projectCall true (Kernel.preAt cd p input lane) = Kernel.projectCall true (precompileWord cd p input) := by
    cases lane <;> simp only [Kernel.preAt, precompileWord] <;> cases precompileBytes cd p input <;> rfl
  rw [← eq]
  exact matchCall _ _

theorem inlineStep {α : Sort _} (a b : α) (h : a = b) : a = b := h

theorem negWord (m a : Nat) (h : 0 < m ∧ m < 2 ^ 256) :
    Mod.neg m a = wmod (wsub m (wmod a m)) m := by
  simp only [Mod.neg, wmod, ite_eq_right (Nat.ne_of_gt h.1), wsub]
  rw [Nat.add_sub_assoc (Nat.le_of_lt (Nat.mod_lt a h.1)), Nat.add_mod_left,
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le m _) h.2)]

/-- A helper's bind is outside its choice or its loop. The body runs the
    continuation inside. Prove that reassociation on the source side only,
    leaving the body's (potentially large) unfolding to the kernel. -/
theorem frameBind {α β γ : Type} (x : May α) (f : α → May β) (g : β → May γ) :
    Except.bind (Except.bind x f) g = Except.bind x (fun a => Except.bind (f a) g) := by
  cases x <;> rfl

theorem frameChoice {α β : Type} (p : Prop) [Decidable p] (a b : May α) (k : α → May β) :
    Except.bind (if p then a else b) k = if p then Except.bind a k else Except.bind b k := by
  split <;> rfl

-- A legacy caller can bind a direct decoder result. Simplify those
-- constructors just as pure_bind and raiseBind do for pure and throw.
private theorem bindOk {α β : Type} (x : α) (k : α → May β) :
    ((Except.ok x : May α) >>= k) = k x := rfl

private theorem bindError {α β : Type} (e : List Nat) (k : α → May β) :
    ((Except.error e : May α) >>= k) = .error e := rfl

private theorem resumePure {α β : Type} (x : α) (k : α → May β) :
    Except.bind (pure x : May α) k = k x := rfl

private theorem resumeContext {β : Type} (x : Call) (k : Call → May β) :
    Except.bind (pure x : May Call) k = k x := rfl

def inlineLink (rhs primary : Expr) (caller : Name := .anonymous) : MetaM Expr := do
  let env ← getEnv
  let mut rules : SimpTheorems := {}
  for lemma in [``Surface.View.runPure, ``Surface.View.runIf, ``Surface.View.runBind, ``Surface.View.runThrow,
      ``bindOk, ``bindError, ``hashSuffix, ``bind_assoc, ``pure_bind, ``idBind, ``bindIf, ``pureStepIf, ``Nat.beq_eq, ``Nat.beq_eq_true_eq, ``chooseEq,
      ``chooseNe, ``chooseLt, ``chooseLe, ``raiseBind, ``testNot, ``decide_eq_true_eq, ``Bool.not_eq_true, ``decide_eq_false_iff_not] do
    rules ← rules.addConst lemma
  let resume := if adder.closedFrames.get (← getOptions) && caller.isAnonymous then ``resumeContext else ``resumePure
  for lemma in coreRules ++ [resume, ``flagOff, ``frameBind, ``frameChoice] do
    rules ← rules.addConst lemma
  let mut inline : NameSet := {}
  let mut todo := rhs.getUsedConstants
  let mut seen : NameSet := {}
  while !todo.isEmpty do
    let c := todo.back!
    todo := todo.pop
    if seen.contains c then continue
    seen := seen.insert c
    if let some i := env.getModuleIdxFor? c then
      -- Prelude decoders are ordinary May helpers. Distribute their binds
      -- just like user-defined helpers while keeping Plain operations opaque.
      let mod := env.header.moduleNames[i.toNat]!
      if ![`Adder.Surface.PreludeSpec, `Adder.Prelude, `Adder.Precompiles].contains mod &&
          [`Init, `Std, `Lean, `Adder].contains mod.getRoot then continue
    let some (.defnInfo info) := env.find? c | continue
    if hasSmartUnfoldingDecl env c then continue
    -- The frame table keeps these calls. Their result encodings need
    -- the concrete source constructors in the proof of the caller.
    if info.type.isAppOf ``Array && env.contains (c.appendAfter "_lt") then continue
    let structured := info.type.getUsedConstants.any fun n => n == ``Array || n == ``Option
    -- A fallible record frame also needs its constructor exposed before
    -- the caller can match a loop over the unpacked slots.
    let record := givesMay info.type &&
      info.type.getUsedConstants.any (frameRecord env)
    let localLoop := !adder.closedFrames.get (← getOptions) &&
      info.value.getUsedConstants.contains ``Core.forLoop
    if !record && !localLoop && adder.scalarFrames.get (← getOptions) && plainFn.hasTag env c &&
        !(structured && info.value.getUsedConstants.any (·.getPrefix == `Adder.Core)) &&
        !inlineHelper env c && !expandAt (← getOptions) c (some 0) caller then
      -- An array choice moves its continuation into each arm. Distribute
      -- it before unfolding the call can substitute the array at each use.
      unless givesMay info.type && !raises env info.value && (info.value.find? fun e => e.isLet && e.letType!.isAppOf ``Array &&
          e.letValue!.consumeMData.isAppOfArity ``_root_.ite 5).isSome do continue
    inline := inline.insert c
    todo := todo ++ info.value.getUsedConstants
  let ctx ← Simp.mkContext (config := {implicitDefEqProofs := false, maxSteps := 500000}) (simpTheorems := #[rules])
  let methods := Simp.mkDefaultMethodsCore #[]
  let post : Simp.Simproc := fun e => do
    let apply (pr : Expr) : Simp.SimpM Simp.Step := do
      let some (_, _, b) := (← inferType pr).eq? | return .continue
      return .visit { expr := b, proof? := some pr }
    if e.isAppOfArity ``Mod.neg 2 || e.isAppOfArity ``fneg 1 then
      let m := if e.isAppOf ``fneg then Lean.mkConst ``P else e.getArg! 0
      if !m.hasFVar && known m && !(← sameTerm m primary) then
        let neg := mkApp2 (mkConst ``negWord) m e.appArg!
        let ty ← inferType neg
        return ← apply (mkApp neg (← mkDecideProof ty.bindingDomain!))
    if e.isAppOfArity ``Id.run 2 then return ← apply (mkApp2 (mkConst ``runId) (e.getArg! 0) e.appArg!)
    if e.isAppOfArity ``Pure.pure 4 && (e.getArg! 0).isConstOf ``Id then
      return ← apply (mkApp2 (mkConst ``pureId) (e.getArg! 2) e.appArg!)
    if e.isAppOfArity ``Bind.bind 6 then
      let x := e.getArg! 4
      if x.isAppOfArity ``_root_.ite 5 then
        return ← apply (mkAppN (mkConst ``bindIf) #[e.getArg! 2, e.getArg! 3, e.getArg! 0, e.getArg! 1,
          x.getArg! 1, x.getArg! 2, x.getArg! 3, x.appArg!, e.appArg!])
    if e.isAppOfArity ``_root_.ite 5 then
      let p := e.getArg! 1
      let chooseArm (yes : Bool) : Simp.SimpM Simp.Step := do
        let d := e.getArg! 2
        let h := mkApp3 (mkConst (if yes then ``of_decide_eq_true else ``of_decide_eq_false)) p d (← mkEqRefl (toExpr yes))
        return ← apply (mkAppN (mkConst (if yes then ``ite_eq_left else ``ite_eq_right) [← getLevel (e.getArg! 0)])
          #[p,d,h,e.getArg! 0,e.getArg! 3,e.appArg!])
      if p.isAppOfArity ``Eq 3 && (p.getArg! 0).isConstOf ``Bool &&
          p.appArg!.isConstOf ``Bool.true then
        if (p.getArg! 1).isConstOf ``Bool.true then return ← chooseArm true
        if (p.getArg! 1).isConstOf ``Bool.false then return ← chooseArm false
      if p.isAppOfArity ``Eq 3 && (p.getArg! 0).isConstOf ``Nat then
        if let some x := (p.getArg! 1).nat? then
          if let some y := p.appArg!.nat? then
            return ← chooseArm (x == y)
      if p.isAppOfArity ``Eq 3 && p.appArg!.isConstOf ``Bool.true && (p.getArg! 1).isAppOf ``Bool.not then
        let d := (p.getArg! 1).appArg!
        if d.isAppOfArity ``Decidable.decide 2 then
          return ← apply (mkApp5 (mkConst ``testNot) (d.getArg! 0) d.appArg! (e.getArg! 0) (e.getArg! 3) e.appArg!)
    methods.post e
  let pre : Simp.Simproc := fun e => do
    let byDef (b : Expr) : Simp.SimpM Simp.Step := do
      let ty ← inferType e
      let pf := mkApp4 (mkConst ``inlineStep [← getLevel ty]) ty e b (← mkEqRefl b)
      return .visit {expr := b, proof? := some pf}
    if e.isAppOfArity ``Core.rangeMay 4 || e.isAppOfArity ``Core.rangePure 4 then
      return ← byDef (← withTransparency .all (unfoldDefinition e))
    if e.isAppOfArity ``Core.tableGet 5 then
      let a := e.getArg! 2
      if let some (b,h) ← tableCertificate? a then
        let pr := mkApp5 (mkConst ``Ap.coreTableBound) a b h (e.getArg! 3) e.appArg!
        return .visit {expr := (← inferType pr).appArg!, proof? := some pr}
    if let some pr := wordChoice? e then
      let some (_,_,rhs) := (← inferType pr).eq? | return .continue
      return .visit {expr := rhs, proof? := some pr}
    if let .letE n ty val body _ := e then
      let val := val.consumeMData
      if val.isAppOfArity ``_root_.ite 5 && isArr (← headForm ty) then
        let k := mkLambda n .default ty body
        let pr := mkApp7 (mkConst ``arrayIf) (← inferType e) (← headForm ty).appArg! (val.getArg! 1) (val.getArg! 2)
          (val.getArg! 3) val.appArg! k
        -- Keep a let in each arm. Beta reduction of k would copy an
        -- entire nested choice into every use of the selected array.
        let arm (a : Expr) := Expr.letE n ty a body true
        let rhs := mkAppN val.getAppFn #[← inferType e, val.getArg! 1, val.getArg! 2,
          arm (val.getArg! 3), arm val.appArg!]
        return .visit {expr := rhs, proof? := some pr}
    if e.isLet then return ← byDef (e.letBody!.instantiate1 e.letValue!)
    if e.isHeadBetaTarget then return ← byDef e.headBeta
    if let some n := e.getAppFn.constName? then
      if let some info ← getMatcherInfo? n then
        let i := info.numParams + 1
        if info.numDiscrs == 1 && e.getAppNumArgs ≥ i + 1 + info.altInfos.size then
          let arg := e.getArg! i
          if arg.getAppFn.constName?.any isPrecompileCall then
            let f ← withLocalDeclD `result (← inferType arg) fun x =>
              mkLambdaFVars #[x] (mkAppN e.getAppFn (e.getAppArgs.set! i x))
            let pr ← if arg.isAppOf ``Precompiles.preWordAt then do
                let eq ← mkAppM ``preWordAt_eq arg.getAppArgs
                let valid ← mkDecideProof (← inferType eq).bindingDomain!
                mkEqTrans (← mkCongrArg f (mkApp eq valid)) (← mkAppM ``matchLane (arg.getAppArgs.push f))
              else if arg.isAppOf ``Kernel.preAt then mkAppM ``matchLane (arg.getAppArgs.push f)
              else mkAppM ``matchCall #[arg,f]
            let some (_,_,b) := (← inferType pr).eq? | return .continue
            return .visit {expr := b, proof? := some pr}
      if inline.contains n then
        if let some b ← withTransparency .all (unfoldDefinition? e) then
          return ← byDef b
    methods.pre e
  let (r, _) ← Simp.main rhs ctx {} { methods with pre, post }
  mkEqSymm (← r.getProof)

theorem encStepIf {σ τ : Type} (enc : σ → τ) (p : Prop) [Decidable p] (a b : ForInStep σ) :
    encStep enc (if p then a else b : Id (ForInStep σ)) = if p then encStep enc a else encStep enc b := by
  split <;> rfl

theorem bindEncoded {σ τ β : Type} (enc : σ → τ) (r : May τ) (x : σ) (k : τ → May β)
    (l : σ → May β) (eq : r = .ok (enc x)) (rest : ∀ y, k (enc y) = l y) :
    Except.bind r k = l x := by
  rw [eq]
  exact rest x

theorem encTurnIf {σ τ : Type} (enc : σ → τ) (p : Prop) [Decidable p] (a b : May (ForInStep σ)) :
    encTurn enc (if p then a else b) = if p then encTurn enc a else encTurn enc b := by
  split <;> rfl

def encoder (t : Expr) : MetaM Expr := withLocalDeclD `s t fun s => do
  mkLambdaFVars #[s] (mixed (← kindsOf t) (← encodeFields s))

theorem encTurnBind {α σ τ : Type} (enc : σ → τ) (r : May α) (k : α → May (ForInStep σ)) :
    encTurn enc (r >>= k) = r >>= fun x => encTurn enc (k x) := by
  cases r <;> rfl

theorem encTurnResume {α σ τ : Type} (enc : σ → τ) (r : May α) (k : α → May (ForInStep σ)) :
    encTurn enc (Except.bind r k) = Except.bind r (fun x => encTurn enc (k x)) := by
  cases r <;> rfl

theorem skipped {σ α : Type} (f : Nat → σ → May (ForInStep σ)) (k : σ → May α)
    (n : Nat) (s : σ) (h : n = 0) : Except.bind (loopExc f n s) k = k s := by rw [h]; rfl

theorem loopParams {σ α : Type} (f : Nat → σ → May (ForInStep σ)) (k : σ → May α)
    (n m : Nat) (s t : σ) (h : n = m) (e : s = t) :
    Except.bind (loopExc f n s) k = Except.bind (loopExc f m t) k := by rw [h,e]

private def containsLoop (e : Expr) : Bool :=
  (e.find? fun x => (x.isAppOfArity ``loopId 4 || x.isAppOfArity ``loopExc 5) && (x.hasFVar || x.hasLooseBVars)).isSome

/-- Inlining moves loops into projections and closures, so traversal
    order need not be the reader's binding order. Match a ready source
    loop against its frame, then abstract its result in the continuation. -/
private def sourceLoop (run src : Expr) : MetaM (Option Expr) := do
  let choices ← IO.mkRef #[]
  src.forEach fun e => do
    if e.isAppOfArity ``loopId 4 && !e.hasLooseBVars &&
        !containsLoop e.appArg! && !containsLoop (e.getArg! 2) then
      if ← kernelSame (run.getArg! 1) (← inferType (← encoder (e.getArg! 0))).bindingBody! then
        choices.modify (·.push e)
  let xs ← choices.get
  if xs.size < 2 then return xs[0]?
  let mut first := none
  for x in xs do
    unless ← kernelSame (run.getArg! 3) (x.getArg! 2) do continue
    let enc ← encoder (x.getArg! 0)
    unless ← kernelSame run.appArg! (mkApp enc x.appArg!) do continue
    if first.isNone then first := some x
    if !containsLoop (x.getArg! 1) then
      let ok ← withLocalDeclD `t (mkConst ``Nat) fun t =>
        withLocalDeclD `s (x.getArg! 0) fun s => do
          let rhs ← mkAppM ``encStep #[enc, mkApp2 (x.getArg! 1) t s]
          kernelSame (mkApp2 (run.getArg! 2) t (mkApp enc s)) rhs
      if ok then return some x
  return first <|> xs[0]?

theorem sameChoice {α : Type} (p q : Prop) [Decidable p] [Decidable q]
    (a b c d : α) (hp : p = q) (ha : a = c) (hb : b = d) :
    (if p then a else b) = (if q then c else d) := by
  subst q c d
  split <;> simp_all

theorem constBind {α β : Type} (x : May α) (v : α) (k : α → May β) (h : x = .ok v) :
    (x >>= k) = k v := by rw [h]; rfl

/-- Check an intermediate equation independently, generalizing the current
    telescope. The parent proof uses only its statement. -/
private def cutLink (ty pf : Expr) : MetaM Expr := do
  -- Inside frame_refl the local context includes the declaration
  -- being proved. Capturing it would make the proof look recursive.
  let ctx ← getLCtx
  let xs := ctx.getFVars.filter fun v => !(ctx.get! v.fvarId!).isAuxDecl
  let name ← mkAuxDeclName `turn
  if let some e ← liftM (addWithin (.thmDecl {name,levelParams := [],type := ← mkForallFVars xs ty,value := ← mkLambdaFVars xs pf})) then throw e
  return mkAppN (mkConst name) xs

theorem bindPure {α : Type} (x : May α) : Except.bind x Except.ok = x := by cases x <;> rfl

private def resolveFrame (run : Expr) : MetaM Expr := do
  -- Resolve the function table before supplying the word and array
  -- arguments. Reducing a fully applied table can evaluate a fixed loop.
  let mut call := run
  while call.isApp && call.getAppNumArgs >= 4 do
    let f := call.appFn!.appFn!.appFn!.appFn!
    let .ok fn := ← kernelHead f | break
    unless fn.isLambda do break
    let branch := fn.beta (call.getAppArgs.extract (call.getAppNumArgs - 4) call.getAppNumArgs)
    -- Closed source tables use propositional equality on the frame
    -- index, followed by a dependent cast on the result shape.
    if branch.isAppOfArity ``_root_.ite 5 then
      let p := branch.getArg! 1
      if p.hasFVar then break
      let .ok d := ← kernelHead (mkApp2 (mkConst ``decide) p (branch.getArg! 2)) | break
      if d.isConstOf ``Bool.true then
        call := branch.getArg! 3
        break
      unless d.isConstOf ``Bool.false do break
      call := branch.appArg!
      continue
    unless branch.isAppOfArity ``cond 4 do break
    let .ok d := ← kernelHead (branch.getArg! 1) | break
    if d.isConstOf ``Bool.true then
      call := branch.getArg! 2
      break
    unless d.isConstOf ``Bool.false do break
    call := branch.appArg!
  return call

private def selectSide (b : Expr) (yes : Bool) (h : Expr) : MetaM Expr := do
  let a := b.getAppArgs
  return mkAppN (mkConst (if yes then ``ite_eq_left else ``ite_eq_right) [1])
    #[a[1]!,a[2]!,h,a[0]!,a[3]!,a[4]!]

-- A loop-state case split can decide a tag even when its expression
-- mentions local variables. Reduce the Boolean projection of Decidable:
-- isTrue and isFalse are abbreviations, not constructor heads in Lean 4.36.
private def decidedSide? (b : Expr) : MetaM (Option (Expr × Expr)) := do
  let p := b.getArg! 1
  -- A dynamic guard can contain a large arithmetic DAG. Keep it symbolic.
  if p.hasFVar && !p.getUsedConstants.contains ``Option.isSome &&
      !p.getUsedConstants.contains ``Option.some then return none
  let d := b.getArg! 2
  let .ok v := ← kernelHead (mkApp2 (mkConst ``decide) p d)
    | return none
  let yes := v.isConstOf ``Bool.true
  unless yes || v.isConstOf ``Bool.false do return none
  let h := mkApp3 (mkConst (if yes then ``of_decide_eq_true else ``of_decide_eq_false)) p d (← mkEqRefl v)
  return some (← selectSide b yes h, if yes then b.getArg! 3 else b.appArg!)

theorem sameBind (σ α : Type) (a b : May σ) (k l : σ → May α)
    (ha : a = b) (hk : ∀ s, k s = l s) :
    Except.bind a k = Except.bind b l := by rw [ha, funext hk]

private def sameBindProof (l r h : Expr) (go : Expr → Expr → Expr → MetaM Expr) : MetaM Expr := do
  let hk ← withLocalDeclD `s (l.getArg! 1) fun s => do
    let e ← go s (l.appArg!.beta #[s]) (r.appArg!.beta #[s])
    mkLambdaFVars #[s] e
  return mkAppN (mkConst ``sameBind) #[l.getArg! 1,l.getArg! 2,l.appFn!.appArg!,r.appFn!.appArg!,
    l.appArg!,r.appArg!,h,hk]

-- The source simplifier distributes a bind over a throwing helper's
-- tests. Mirror that distribution on the interpreter side, preserving
-- the callee's result encoding in the success continuation.
private partial def linkTests (lhs src : Expr) : MetaM Expr := do
  if src.isAppOfArity ``Except.bind 5 then
    let x := src.getArg! 3
    if x.isAppOfArity ``Pure.pure 4 || x.isAppOfArity ``Except.ok 3 then
      return ← linkTests lhs (src.appArg!.beta #[x.appArg!])
  let choice := src.isAppOfArity ``_root_.ite 5
  unless choice || src.getAppFn.isFVar || src.isAppOf ``Except.bind do return ← mkEqRefl src
  -- Use the interpreter equations before exposing a choice. Conversion
  -- across a join can otherwise unfold both copies of its continuation.
  let a := lhs.headBeta
  if a.isAppOfArity ``Ap.run 9 then
    let args := a.getAppArgs
    let op ← headForm args[3]!
    if op.isAppOf ``Ap.req then
      let name := if (op.getArg! 0).isConstOf ``Bool.true then ``Ap.run.eq_4 else ``Ap.run.eq_5
      let h := mkAppN (mkConst name) (args[:3].toArray ++ args[4:].toArray ++ op.getAppArgs[1:].toArray)
      return ← mkEqTrans h (← linkTests (← inferType h).appArg! src)
    let eqn := match op.getAppFn.constName? with
      | some ``Ap.ret => some ``Ap.run.eq_1
      | some ``Ap.call => some ``Ap.run.eq_8
      | some ``Ap.word => some ``Ap.run.eq_2
      | some ``Ap.arr => some ``Ap.run.eq_3
      | some ``Ap.join => some ``Ap.run.eq_6
      | _ => none
    if let some name := eqn then
      let h := mkAppN (mkConst name) (args[:3].toArray ++ args[4:].toArray ++ op.getAppArgs)
      return ← mkEqTrans h (← linkTests (← inferType h).appArg! src)
  let view (x : Expr) := withCanUnfoldPred (fun _ c => pure (![ ``Except.bind, ``_root_.ite, ``loopExc ].contains c.name)) (headForm x)
  let b ← view lhs
  if b.isAppOf ``Except.bind then
    -- Expose a retained callee's join under its bind by congruence.
    -- Conversion here can repeatedly reduce the callee's continuation.
    let run := b.getArg! 3
    if run.isAppOfArity ``Ap.run 9 then
      let args := run.getAppArgs
      let op ← headForm args[3]!
      if op.isAppOf ``Ap.join then
        let step := mkAppN (mkConst ``Ap.run.eq_6) (args[:3].toArray ++ args[4:].toArray ++ op.getAppArgs)
        let h ← mkCongrFun (← mkCongrArg b.appFn!.appFn! step) b.appArg!
        return ← mkEqTrans h (← linkTests (← inferType h).appArg! src)
    let t ← view (← resolveFrame b.appFn!.appArg!)
    -- A closed table can return a pure value before the retained call.
    -- Only test the identity continuation once that prefix is consumed.
    if t.isAppOf ``Except.ok then
      let h := mkAppN (mkConst ``constBind) #[b.getArg! 1,b.getArg! 2,run,t.appArg!,b.appArg!,← mkEqRefl t]
      return ← mkEqTrans h (← linkTests (b.appArg!.beta #[t.appArg!]) src)
    if !choice && !src.isAppOf ``Except.bind then
      -- Inspect the return on a fresh value, without comparing the entire
      -- bind against a source term that may contain the whole frame table.
      let identity ← withLocalDeclD `s (b.getArg! 1) fun s => do
        let body ← view (b.appArg!.beta #[s])
        unless body.isAppOfArity ``Except.ok 3 do return false
        return ← kernelSame body.appArg! s
      if identity then return mkApp2 (mkConst ``bindPure) (b.getArg! 1) (b.getArg! 3)
      return ← mkEqRefl src
    -- An intermediate stage can itself start by calling a fallible
    -- frame. Expose its first test before distributing the outer bind.
    if t.isAppOfArity ``Except.bind 5 then
      let h := mkAppN (mkConst ``frameBind) #[t.getArg! 1,t.getArg! 2,b.getArg! 2,
        t.getArg! 3,t.appArg!,b.appArg!]
      return ← mkEqTrans h (← linkTests (← inferType h).appArg! src)
    if t.isAppOfArity ``_root_.ite 5 then
      let h := mkAppN (mkConst ``frameChoice) #[b.getArg! 1,b.getArg! 2,t.getArg! 1,t.getArg! 2,
        t.getArg! 3,t.appArg!,b.appArg!]
      return ← mkEqTrans h (← linkTests (← inferType h).appArg! src)
    -- A throwing arm has no continuation. Its result type can be a
    -- nominal word on one side and the frame's scalar slot on the other.
    if t.isAppOf ``Except.error then return ← mkEqRefl src
    -- Match the retained call once, then link its success continuation.
    if src.isAppOfArity ``Except.bind 5 then
      return ← sameBindProof b src (← mkEqRefl t) (fun _ => linkTests)
  if choice && b.isAppOfArity ``_root_.ite 5 then
    if let some (sel, next) ← decidedSide? b then
      return ← mkEqTrans sel (← linkTests next src)
    unless ← kernelSame (b.getArg! 1) (src.getArg! 1) do
      return ← mkEqRefl src
    let yes ← linkTests (b.getArg! 3) (src.getArg! 3)
    let no ← linkTests b.appArg! src.appArg!
    let choice := mkAppN (mkConst ``sameChoice) #[b.getArg! 0,b.getArg! 1,src.getArg! 1,
      b.getArg! 2,src.getArg! 2,b.getArg! 3,b.appArg!,src.getArg! 3,src.appArg!,
      ← mkEqRefl (src.getArg! 1),yes,no]
    return ← cutLink (← mkEq lhs src) choice
  mkEqRefl src

theorem encYield {σ τ : Type} (enc : σ → τ) (s : σ) :
    encTurn enc (pure (.yield s)) = .ok (.yield (enc s)) := rfl

theorem encDone {σ τ : Type} (enc : σ → τ) (s : σ) :
    encTurn enc (pure (.done s)) = .ok (.done (enc s)) := rfl

private def limbRules : MetaM SimpTheorems := do
  let mut rules : SimpTheorems := {}
  for lemma in [``limbSet, ``limbReplicate, ``limbIf, ``limbLiteral, ``encYield, ``encDone] do
    rules ← rules.addConst lemma
  return rules

mutual

/-- Check a single turn, by cases on the Boolean fields of the source
    state. Push the encoding through the source's choices only. -/
partial def linkTurn (goal : MVarId) (fields : List Expr) (cont : Bool := false) : MetaM Unit := goal.withContext do
  if let x :: xs := fields then
    let t ← headForm (← inferType x)
    if t.isAppOf ``Prod || t.isConstOf ``Bool || t.isAppOf ``Option || (← recordFields? t).isSome then
      for sub in ← goal.cases x.fvarId! do
        linkTurn sub.mvarId (sub.fields.toList ++ xs.map sub.subst.apply) cont
    else linkTurn goal xs cont
  else
    let some (_, lhs, rhs) := (← goal.getType).eq? | throwError "expected a turn equation"
    if cont && (rhs.headBeta.isAppOf ``_root_.ite || rhs.headBeta.isAppOf ``Except.bind || (rhs.headBeta.isAppOfArity ``Bind.bind 6 && (rhs.headBeta.getArg! 4).isAppOf ``loopExc)) then
      -- Splitting the loop state can resolve an option match. Distribute
      -- its newly exposed tests before matching the continuation.
      let target := rhs.headBeta
      if target.isAppOfArity ``Except.bind 5 then
        if let some n := (target.getArg! 3).getAppFn.constName? then
          if (← getMatcherInfo? n).isSome then
            let mut rules : SimpTheorems := {}
            for lemma in [``frameChoice, ``frameBind, ``Ap.resumeOk, ``Ap.resumeFail, ``resumePure] do
              rules ← rules.addConst lemma
            let (r, _) ← Meta.simp target (← Simp.mkContext (simpTheorems := #[rules]))
            let pr ← mkEqTrans (← linkPure lhs r.expr) (← mkEqSymm (← r.getProof))
            goal.assign (← cutLink (← goal.getType) pr)
            return
      let pr ← linkPure lhs target
      goal.assign (← cutLink (← goal.getType) pr)
      return
    let post : Simp.Simproc := fun e => do
      if e.isAppOfArity ``encTurn 4 && (e.appArg!.isAppOfArity ``Pure.pure 4 || e.appArg!.isAppOfArity ``Except.ok 3) then
        let x := e.appArg!.appArg!
        if x.isAppOf ``ForInStep.yield || x.isAppOf ``ForInStep.done then
          let lemma := if x.isAppOf ``ForInStep.yield then ``encYield else ``encDone
          let pr := mkAppN (mkConst lemma) #[e.getArg! 0,e.getArg! 1,e.getArg! 2,x.appArg!]
          return .visit {expr := (← inferType pr).appArg!, proof? := some pr}
      if e.isAppOfArity ``encTurn 4 && e.appArg!.isAppOfArity ``Except.bind 5 then
        let x := e.appArg!
        let pr := mkAppN (mkConst ``encTurnResume) #[x.getArg! 1,e.getArg! 0,e.getArg! 1,e.getArg! 2,x.getArg! 3,x.appArg!]
        return .visit {expr := (← inferType pr).appArg!, proof? := some pr}
      if e.isAppOfArity ``encTurn 4 && e.appArg!.isAppOfArity ``Bind.bind 6 then
        let x := e.appArg!
        let pr := mkAppN (mkConst ``encTurnBind) #[x.getArg! 2,e.getArg! 0,e.getArg! 1,e.getArg! 2,x.getArg! 4,x.appArg!]
        return .visit {expr := (← inferType pr).appArg!, proof? := some pr}
      if (e.isAppOfArity ``encStep 4 || e.isAppOfArity ``encTurn 4) && e.appArg!.isAppOfArity ``_root_.ite 5 then
        let x := e.appArg!
        let lemma := if e.isAppOf ``encStep then ``encStepIf else ``encTurnIf
        let pr := mkAppN (mkConst lemma) #[e.getArg! 0, e.getArg! 1, e.getArg! 2,
          x.getArg! 1, x.getArg! 2, x.getArg! 3, x.appArg!]
        return .visit {expr := (← inferType pr).appArg!, proof? := some pr}
      return .done {expr := e}
    let rules ← limbRules
    let ctx ← Simp.mkContext (config := {implicitDefEqProofs := false, maxSteps := 500000}) (simpTheorems := #[rules])
    let methods := Simp.mkDefaultMethodsCore #[]
    let rhs ← if rhs.isAppOf ``encTurn || rhs.isAppOf ``encStep then do
      -- A kept frame can leave lets around the turn’s final conditional.
      let step ← withCanUnfoldPred (fun _ c => pure (![ ``Bind.bind, ``Except.bind, ``_root_.ite, ``Pure.pure,
        ``Except.ok, ``loopExc, ``ForInStep.yield, ``ForInStep.done ].contains c.name)) (headForm rhs.appArg!)
      pure (mkApp rhs.appFn! step.consumeMData)
    else pure rhs
    let (r, _) ← Simp.main rhs ctx {} { methods with post := fun e => do
      let step ← post e
      if let .visit _ := step then return step
      methods.post e }
    let pr ← mkEqTrans (← linkPure lhs r.expr) (← mkEqSymm (← r.getProof))
    goal.assign (← if cont then cutLink (← goal.getType) pr else pure pr)

/-- Match the pure loop in the source to the exceptional loop in the
    interpreter. The kernel checks the initial state and continuation as
    well as the turn equation. -/
partial def linkPure (lhs src : Expr) : MetaM Expr := do
  let view (x : Expr) := withCanUnfoldPred (fun _ c => pure (c.name != ``Except.bind && c.name != ``_root_.ite &&
    c.name != ``loopExc)) (headForm x)
  -- A final loop has no explicit continuation. Give it the identity
  -- continuation so the same loopExc_link proof covers both positions.
  if src.isAppOfArity ``loopExc 5 then
    let h := mkApp2 (mkConst ``bindPure) (src.getArg! 1) src
    return ← mkEqTrans (← linkPure lhs (← inferType h).appFn!.appArg!) h
  if src.isAppOfArity ``Except.bind 5 then
    let x := src.getArg! 3
    if x.isAppOfArity ``Pure.pure 4 || x.isAppOfArity ``Except.ok 3 then
      return ← linkPure lhs (src.appArg!.beta #[x.appArg!])
  if !containsLoop src && !src.getUsedConstants.contains ``Bind.bind &&
      !src.getUsedConstants.contains ``loopId then return ← linkTests lhs src
  unless src.isAppOf ``Bind.bind || src.isAppOf ``Except.bind || src.isAppOf ``_root_.ite || src.isAppOf ``encStep || src.isAppOf ``encTurn do
    let v ← withCanUnfoldPred (fun _ c => pure (![ ``Bind.bind, ``_root_.ite, ``loopExc, ``loopId, ``Pure.pure, ``Except.ok ].contains c.name)) (headForm src)
    if v != src then return ← linkPure lhs v
  if src.isAppOfArity ``Bind.bind 6 && !(src.getArg! 4).isAppOf ``loopExc then
    let x := src.getArg! 4
    let v ← withCanUnfoldPred (fun _ c => pure (![ ``Bind.bind, ``_root_.ite, ``loopExc, ``loopId, ``Pure.pure, ``Except.ok ].contains c.name)) (headForm x)
    if v.isAppOfArity ``_root_.ite 5 then
      let h := mkAppN (mkConst ``bindIf) #[src.getArg! 2,src.getArg! 3,src.getArg! 0,src.getArg! 1,
        v.getArg! 1,v.getArg! 2,v.getArg! 3,v.appArg!,src.appArg!]
      return ← mkEqTrans (← linkPure lhs (← inferType h).appArg!) (← mkEqSymm h)
    if v != x then return ← linkPure lhs (mkApp2 src.appFn!.appFn! v src.appArg!)
    if v.isAppOfArity ``Bind.bind 6 then
      let h := mkAppN (mkConst ``frameBind) #[v.getArg! 2,v.getArg! 3,src.getArg! 3,
        v.getArg! 4,v.appArg!,src.appArg!]
      let a ← withLocalDeclD `a (v.getArg! 2) fun a => do
        let k := mkApp2 src.appFn!.appFn! (mkApp v.appArg! a).headBeta src.appArg!
        mkLambdaFVars #[a] k
      let next := mkAppN src.getAppFn #[src.getArg! 0,src.getArg! 1,v.getArg! 2,src.getArg! 3,v.getArg! 4,a]
      return ← mkEqTrans (← linkPure lhs next) (← mkEqSymm h)
  if src.isAppOfArity ``Bind.bind 6 && (src.getArg! 4).isAppOf ``loopExc && !(src.getArg! 4).hasFVar &&
      !lhs.getUsedConstants.contains ``Ap.loop then
    let a ← headForm (src.getArg! 4)
    if a.isAppOf ``Except.ok then
      let eq := mkAppN (mkConst ``constBind) #[src.getArg! 2,src.getArg! 3,src.getArg! 4,a.appArg!,src.appArg!,← mkEqRefl a]
      return ← mkEqTrans (← linkPure lhs (mkApp src.appArg! a.appArg!).headBeta) (← mkEqSymm eq)
  if src.isAppOfArity ``Bind.bind 6 && ((src.getArg! 4).isAppOfArity ``Pure.pure 4 || (src.getArg! 4).isAppOfArity ``Except.ok 3) then
    let a := (src.getArg! 4).appArg!
    let pr ← linkPure lhs (mkApp src.appArg! a).headBeta
    if adder.scalarFrames.get (← getOptions) then
      let eq := mkAppN (mkConst ``constBind) #[src.getArg! 2,src.getArg! 3,src.getArg! 4,a,src.appArg!,← mkEqRefl (src.getArg! 4)]
      return ← mkEqTrans pr (← mkEqSymm eq)
    return pr
  if src.isAppOfArity ``_root_.ite 5 && !(src.getArg! 1).hasFVar then
    if let some (sel, next) ← decidedSide? src then
      return ← mkEqTrans (← linkPure lhs next) (← mkEqSymm sel)
  -- Across a bind, unfold the generated continuation by its equations.
  -- Asking the kernel to compare a nested join directly with its WHNF
  -- can force evaluation of the arithmetic in the preceding turn.
  let a := lhs.headBeta
  let a ← if a.isAppOfArity ``Ap.run 9 then pure (mkAppN a.getAppFn (a.getAppArgs.set! 3 (← headForm (a.getArg! 3)))) else pure a
  if a.isAppOfArity ``Ap.run 9 then
    let args := a.getAppArgs
    let op := args[3]!
    let frames := adder.scalarFrames.get (← getOptions)
    let eqn := match op.getAppFn.constName? with
      -- A return may immediately enter another frame. Expose the
      -- continuation before reducing its bind or the kernel can try
      -- to evaluate the entire suffix while comparing the two sides.
      | some ``Ap.ret => if frames then some ``Ap.run.eq_1 else none
      | some ``Ap.word => some ``Ap.run.eq_2
      | some ``Ap.arr => some ``Ap.run.eq_3
      | some ``Ap.join => some ``Ap.run.eq_6
      | some ``Ap.loop => some ``Ap.run.eq_7
      | some ``Ap.call => some ``Ap.run.eq_8
      | _ => none
    if let some name := eqn then
      let h := mkAppN (mkConst name) (args[:3].toArray ++ args[4:].toArray ++ op.getAppArgs)
      let next := (← inferType h).appArg!
      -- A retained straight-line helper can reduce to ok before the next
      -- source loop. Stop at loopExc so a recursive callee stays symbolic.
      if op.isAppOf ``Ap.call && next.isAppOf ``Except.bind then
        let call ← view (← resolveFrame next.appFn!.appArg!)
        if call.isAppOf ``Except.ok then
          let step := (mkApp next.appArg! call.appArg!).headBeta
          let rest ← linkPure step src
          if adder.scalarFrames.get (← getOptions) then
            let bind := mkAppN (mkConst ``constBind) #[next.getArg! 1,next.getArg! 2,next.appFn!.appArg!,call.appArg!,next.appArg!,← mkEqRefl call]
            return ← mkEqTrans h (← mkEqTrans bind rest)
          return ← mkEqTrans h rest
      return ← mkEqTrans h (← linkPure next src)
  let b ← view lhs
  if b.isAppOfArity ``_root_.ite 5 then
    if let some (sel, next) ← decidedSide? b then
      return ← mkEqTrans sel (← linkPure next src)
  if b.isAppOfArity ``_root_.ite 5 && src.isAppOfArity ``_root_.ite 5 then
    let h ← linkPure (b.getArg! 3) (src.getArg! 3)
    let k ← linkPure b.appArg! src.appArg!
    let hp ← mkEqRefl (src.getArg! 1)
    return mkAppN (mkConst ``sameChoice) #[b.getArg! 0,b.getArg! 1,src.getArg! 1,
      b.getArg! 2,src.getArg! 2,b.getArg! 3,b.appArg!,src.getArg! 3,src.appArg!,
      hp,h,k]
  unless b.isAppOf ``Except.bind do
    return ← mkEqRefl src
  let run := b.appFn!.appArg!
  if !run.isAppOfArity ``loopExc 5 then
    -- Expose a shared helper's loop before matching its continuation.
    let call ← resolveFrame run
    let t ← view call
    if t.isAppOfArity ``Except.bind 5 then
      let h := mkAppN (mkConst ``frameBind) #[t.getArg! 1,t.getArg! 2,b.getArg! 2,
        t.getArg! 3,t.appArg!,b.appArg!]
      return ← mkEqTrans h (← linkPure (← inferType h).appArg! src)
    -- A reverting frame can precede a loop too. Distribute its bind
    -- just as in linkTests, then link the continuation with loop support.
    if src.isAppOfArity ``_root_.ite 5 then
      if t.isAppOfArity ``_root_.ite 5 then
        let h := mkAppN (mkConst ``frameChoice) #[b.getArg! 1,b.getArg! 2,t.getArg! 1,t.getArg! 2,
          t.getArg! 3,t.appArg!,b.appArg!]
        return ← mkEqTrans h (← linkPure (← inferType h).appArg! src)
    if t.isAppOf ``Except.ok then
      let bind := mkAppN (mkConst ``constBind) #[b.getArg! 1,b.getArg! 2,run,t.appArg!,b.appArg!,← mkEqRefl t]
      return ← mkEqTrans bind (← linkPure (b.appArg!.beta #[t.appArg!]) src)
  unless run.isAppOfArity ``loopExc 5 do return ← mkEqRefl src
  let matchArgs (n s : Expr) := do
    let init ← if s.getUsedConstants.contains ``Array.map then do
        let (r,_) ← Meta.simp s (← Simp.mkContext (simpTheorems := #[← limbRules]))
        mkEqSymm (← r.getProof)
      else mkEqRefl s
    pure <| mkAppN (mkConst ``loopParams) #[run.getArg! 1,b.getArg! 2,run.getArg! 2,b.appArg!,
      run.getArg! 3,n,run.appArg!,s,← mkEqRefl n,init]
  if (src.isAppOfArity ``Bind.bind 6 || src.isAppOfArity ``Except.bind 5) && src.appFn!.appArg!.isAppOfArity ``loopExc 5 then
    let loop := src.appFn!.appArg!
    let t := loop.getArg! 1
    let enc ← encoder t
    if (← kernelSame (run.getArg! 1) (← inferType enc).bindingBody!) &&
        !containsLoop loop.appArg! && !containsLoop (loop.getArg! 3) &&
        (← kernelSame (run.getArg! 3) (loop.getArg! 3)) then
      let lemma := mkAppN (mkConst ``loopExc_link) #[t, run.getArg! 1, src.appFn!.appFn!.appArg!, enc,
        loop.getArg! 2, run.getArg! 2]
      let prove (l : Expr) (n : Nat) : MetaM Expr := do
        let goal ← mkFreshExprSyntheticOpaqueMVar (← headForm (← inferType l)).bindingDomain!
        let (ids, sub) ← goal.mvarId!.introN n
        linkTurn sub [mkFVar ids.back!] (n == 1)
        return mkApp l (← instantiateMVars goal)
      let l := mkApp2 (← prove lemma 2) b.appArg! src.appArg!
      let h ← matchArgs (loop.getArg! 3) (mkApp enc loop.appArg!)
      return ← mkEqTrans h (mkApp2 (← prove l 1) (loop.getArg! 3) loop.appArg!)
  let some loop ← sourceLoop run src | return ← mkEqRefl src
  let f := loop.getArg! 1
  let g := run.getArg! 2
  let enc ← encoder (loop.getArg! 0)
  let lemma ← mkAppM ``loopId_link #[enc, f, g]
  let goal ← mkFreshExprSyntheticOpaqueMVar (← headForm (← inferType lemma)).bindingDomain!
  let (ids, turn) ← goal.mvarId!.introN 2
  linkTurn turn [mkFVar ids[1]!]
  let eq := mkApp3 lemma (← instantiateMVars goal) (loop.getArg! 2) loop.appArg!
  -- Check the continuation at a fresh result. Otherwise comparing a
  -- later branch can force kernel reduction of a closed loop count.
  let (l,cont) ← withLocalDeclD `result (loop.getArg! 0) fun x => do
    let rest := mkApp b.appArg! (mkApp enc x)
    -- Simp can leave the old spelling of a test in its instance.
    -- Rebuild it before abstracting a loop out of that test.
    let body ← Meta.transform src (post := fun e => do
      if e == loop then return .done x
      if e.isAppOfArity ``_root_.ite 5 && ((e.getArg! 1).find? (· == x)).isSome then
        let dec ← synthInstance (mkApp (mkConst ``Decidable) (e.getArg! 1))
        return .done (mkApp3 e.appFn!.appFn!.appFn! dec (e.getArg! 3) e.appArg!)
      return .done e)
    let pr ← linkPure rest body
    let pr ← if adder.scalarFrames.get (← getOptions) then cutLink (← mkEq rest body) pr else pure pr
    return (← mkLambdaFVars #[x] body, ← mkLambdaFVars #[x] pr)
  let h ← matchArgs (loop.getArg! 2) (mkApp enc loop.appArg!)
  let bind := (← inferType h).appArg!
  let pr ← mkEqTrans h (mkAppN (mkConst ``bindEncoded) #[loop.getArg! 0, run.getArg! 1, b.getArg! 2, enc,
    bind.appFn!.appArg!, loop, b.appArg!, l, eq, cont])
  return pr

end


theorem maskedCount (μ : Nat) (cd : Call) (c : Trie Nat) (r : Nat) (t : Cnd) (n : E) :
    E.den μ cd (.ite t.word (.num 0) n) c r =
      if t.holds μ cd c r then 0 else E.den μ cd n c r := by
  simp only [E.den, choose, (word_den μ cd c r t).1]
  split <;> simp [*]
theorem replaceCount (μ : Nat) (cd : Call) (F : AFns) (c : Trie Nat) (ac : Trie (Array Nat))
    (r : Nat) (α : Type) (K : List Val → Trie Nat → Trie (Array Nat) → May α)
    (x : E) (ks : List Bool) (init : List Val) (cw : List E) (wc : Bool) (ca : List Nat)
    (body : Ap) (at_ : Nat) (rest : Ap) (y : E) (h : x.den μ cd c r = y.den μ cd c r) :
    Ap.run μ cd F (.loop x ks init cw wc ca body at_ rest) c ac r α K =
    Ap.run μ cd F (.loop y ks init cw wc ca body at_ rest) c ac r α K := by
  have hw : denOuts μ cd (cwAll x cw wc) c r = denOuts μ cd (cwAll y cw wc) c r := by
    cases wc <;> simp [cwAll, denOuts_append, denOuts, h]
  have hl : (cwAll x cw wc).length = (cwAll y cw wc).length := by cases wc <;> simp [cwAll]
  rw [Ap.run.eq_7, Ap.run.eq_7, hw, hl, h]

private theorem afterRun (μ : Nat) (cd : Call) (F : AFns) (p : Ap) (c : Trie Nat) (ac : Trie (Array Nat))
    (r : Nat) (α β : Type) (K : List Val → Trie Nat → Trie (Array Nat) → May α) (k : α → May β) :
    Except.bind (p.run μ cd F c ac r α K) k =
      p.run μ cd F c ac r β (fun vs w a => Except.bind (K vs w a) k) := by
  induction p generalizing c ac K with
  | ret => rfl
  | word _ _ _ ih | arr _ _ _ ih => exact ih _ _ _
  | req alt _ _ _ _ ih => cases alt <;> rw [Ap.run, Ap.run] <;> split <;> first | rfl | exact ih _ _ _
  | join _ _ _ _ _ _ ia ib ir =>
    rw [Ap.run, Ap.run]
    split
    · rw [ia]; simp only [ir]
    · rw [ib]; simp only [ir]
  | loop _ _ _ _ _ _ _ _ _ _ ih | call _ _ _ _ _ ih =>
    rw [Ap.run, Ap.run, frameBind]
    simp only [ih]

theorem runJoined (μ : Nat) (cd : Call) (F : AFns) (c : Trie Nat) (ac : Trie (Array Nat))
    (r : Nat) (α : Type) (K : List Val → Trie Nat → Trie (Array Nat) → May α)
    (t : Cnd) (a b : Ap) (ks : List Bool) (d : Nat) (rest : Ap) :
    Ap.run μ cd F (.join t a b ks d rest) c ac r α K =
      Except.bind (if t.holds μ cd c r then
        a.run μ cd F c ac r (StK ks) (fun vs w ar => .ok (packV μ cd ks vs w ar r))
      else
        b.run μ cd F c ac r (StK ks) (fun vs w ar => .ok (packV μ cd ks vs w ar r)))
        fun s => rest.run μ cd F (bindS ks d s (c,ac)).1 (bindS ks d s (c,ac)).2 r α K := by
  rw [Ap.run]
  split <;> rw [afterRun] <;> rfl

private theorem onceBind {σ α : Type} (f : Nat → σ → May (ForInStep σ)) (s : σ) (k : σ → May α) :
    Except.bind (loopExc f 1 s) k =
    Except.bind (f 1 s) (fun x => match x with | .done y | .yield y => k y) := by
  rw [loopExc]
  cases f 1 s with
  | error => rfl
  | ok v => cases v <;> rfl

theorem runOnce (μ : Nat) (cd : Call) (F : AFns) (c : Trie Nat) (ac : Trie (Array Nat))
    (r : Nat) (α : Type) (K : List Val → Trie Nat → Trie (Array Nat) → May α)
    (ks : List Bool) (init : List Val) (cw : List E) (ca : List Nat) (body : Ap) (d : Nat) (rest : Ap) :
    Ap.run μ cd F (.loop (.num 1) ks init cw false ca body d rest) c ac r α K =
      let p := bindS ks 0 (packV μ cd ks init c ac r)
        (puts .nil ks.length (denOuts μ cd cw c r), aputs .nil (ks.length + cw.length) (ca.map (aval ac)))
      Except.bind (body.run μ cd F p.1 p.2 1 (StK ks) (fun vs w a => .ok (packV μ cd ks vs.tail w a 1)))
        fun s => rest.run μ cd F (bindS ks d s (c,ac)).1 (bindS ks d s (c,ac)).2 r α K := by
  rw [Ap.run]
  simp only [E.den, cwAll, Bool.cond_false]
  rw [onceBind, afterRun, afterRun]
  simp only [endA, Except.bind]
  congr 1
  funext vs w a
  cases (hdV vs).wd μ cd w (min 1 1) <;> rfl

theorem sameLoop (σ α : Type) (f g : Nat → σ → May (ForInStep σ)) (n m : Nat) (a b : σ)
    (k l : σ → May α) (hf : f = g) (hn : n = m) (ha : a = b) (hk : ∀ s, k s = l s) :
    Except.bind (loopExc f n a) k = Except.bind (loopExc g m b) l := by
  rw [hf,hn,ha,funext hk]
/-- Match loop closures by their captured values. Comparing their
    unfolded bodies can otherwise force an entire closed exponentiation. -/
theorem sameTurn (μ : Nat) (cd : Call) (F : AFns) (body : Ap) (ks : List Bool)
    (n m : Nat) (w w' : List Nat) (a a' : List (Array Nat)) (d : Nat)
    (hn : n = m) (hw : w = w') (ha : a = a') :
    (fun t s => Ap.run μ cd F body
      (bindS ks 0 s (puts .nil ks.length w, aputs .nil d a)).1
      (bindS ks 0 s (puts .nil ks.length w, aputs .nil d a)).2
      (min t n) (ForInStep (StK ks)) (fun vs c ac => endA μ cd ks vs c ac (min t n))) =
    (fun t s => Ap.run μ cd F body
      (bindS ks 0 s (puts .nil ks.length w', aputs .nil d a')).1
      (bindS ks 0 s (puts .nil ks.length w', aputs .nil d a')).2
      (min t m) (ForInStep (StK ks)) (fun vs c ac => endA μ cd ks vs c ac (min t m))) := by
  rw [hn,hw,ha]

private def unfoldRun (a : Expr) (name : Name) : Expr :=
  let args := a.getAppArgs
  mkAppN (mkConst name) (args[:3].toArray ++ args[4:].toArray ++ args[3]!.getAppArgs)


/-- Clear only the cells touched by this turn, including repeated or
    out-of-range indices. No allocation or length scan at the back edge. -/
def eraseWrites (a : Array Nat) : List Nat → Array Nat
  | [] => a
  | i :: is => eraseWrites (a.set! i 0) is

theorem eraseComm (i : Nat) (is : List Nat) (a : Array Nat) :
    eraseWrites (a.set! i 0) is = (eraseWrites a is).set! i 0 := by
  induction is generalizing a with
  | nil => rfl
  | cons j is ih =>
    have e : (a.set! i 0).set! j 0 = (a.set! j 0).set! i 0 := by
      by_cases he : i = j
      · rw [he]
      apply Array.toList_inj.mp
      simp only [toList_set, ← list_set_setAt]
      exact List.set_comm 0 0 he
    rw [eraseWrites, e, ih, eraseWrites]

theorem eraseStep (a : Array Nat) (n : Nat) (is : List Nat) (i v : Nat)
    (h : eraseWrites a is = Array.replicate n 0) :
    eraseWrites (a.set! i v) (i :: is) = Array.replicate n 0 := by
  have e : (a.set! i v).set! i 0 = a.set! i 0 := by
    apply Array.toList_inj.mp
    simp only [toList_set, ← list_set_setAt, List.set_set]
  rw [eraseWrites, e, eraseComm, h]
  apply Array.toList_inj.mp
  simp only [toList_set, ← list_set_setAt, Array.toList_replicate]
  clear h
  induction n generalizing i with
  | zero => simp
  | succ n ih => cases i <;> simp [List.replicate_succ]

theorem bufferTurn (σ : Type) (x : σ) (m : Nat) (a : Array Nat) (n : Nat) (is : List Nat)
    (h : eraseWrites a is = Array.replicate n 0) :
    Except.ok (stepOf m (eraseWrites a is, x)) =
      encTurn (fun s => (Array.replicate n 0,s)) (.ok (stepOf m x)) := by
  rw [h]
  cases m <;> rfl

private def bufferProof (len b c : Expr) (go : Expr → Expr → MetaM Expr) : MetaM Expr := do
  let run := b.appFn!.appArg!
  let loop := c.appFn!.appArg!
  let σ := loop.getArg! 1
  let init := mkApp3 (mkConst ``Array.replicate [0]) (mkConst ``Nat) len (mkRawNatLit 0)
  let ty ← inferType init
  let pair := fun x => mkApp4 (mkConst ``Prod.mk [0,0]) ty σ init x
  let enc ← withLocalDeclD `s σ fun s => mkLambdaFVars #[s] (pair s)
  let proof ← withLocalDeclD `t (mkConst ``Nat) fun t =>
    withLocalDeclD `s σ fun s => do
      let mut p := (mkApp2 (loop.getArg! 2) t s).headBeta
      let mut clear ← mkEqRefl init
      let mut writes ← mkListLit (mkConst ``Nat) []
      let mut cur := init
      let mut slot := none
      while p.isAppOf ``Ap.run && !(p.getArg! 3).isAppOf ``Ap.ret do
        let a := p.getAppArgs
        let op := a[3]!
        if op.isAppOf ``Ap.arr then
          let o := op.getArg! 1
          if o.isAppOf ``AOp.anew then slot := some (op.getArg! 0)
          if o.isAppOf ``AOp.aset && slot == some (o.getArg! 0) then
            let den := fun x => mkAppN (mkConst ``E.den) #[a[0]!,a[1]!,x,a[4]!,a[6]!]
            let i := den (o.getArg! 1)
            clear := mkAppN (mkConst ``eraseStep) #[cur,len,writes,i,den o.appArg!,clear]
            writes := consLit ``Nat i writes
            cur := (← inferType clear).appFn!.appArg!.appFn!.appArg!
            slot := some (op.getArg! 0)
        let lemma := if op.isAppOf ``Ap.arr then ``Ap.run.eq_3 else ``Ap.run.eq_2
        p := (← inferType (unfoldRun p lemma)).appArg!
      let a := p.getAppArgs
      let vs := a[3]!.appArg!
      let x := mkAppN (mkConst ``packV) #[a[0]!,a[1]!,σ.appArg!,vs.appArg!,a[4]!,a[5]!,a[6]!]
      let m := mkAppN (mkConst ``Val.wd) #[a[0]!,a[1]!,vs.appFn!.appArg!,a[4]!,a[6]!]
      mkLambdaFVars #[t,s] (mkAppN (mkConst ``bufferTurn) #[σ,x,m,cur,len,writes,clear])
  let cont ← withLocalDeclD `s σ fun s => do
    mkLambdaFVars #[s] (← go (b.appArg!.beta #[pair s]) (c.appArg!.beta #[s]))
  return mkAppN (mkConst ``loopExc_link) #[σ,run.getArg! 1,c.getArg! 2,enc,
    loop.getArg! 2,run.getArg! 2,proof,b.appArg!,c.appArg!,cont,loop.getArg! 3,loop.appArg!]

/-- Abstract the payloads but retain the trie shape so both insertion
    and lookup still reduce. The proof applies to the actual frame by
    specialization, with no evaluation of preceding arithmetic. -/
private partial def withFrame (x : Expr) (k : Expr → MetaM Expr) : MetaM Expr := do
  let t ← headForm x
  unless t.isAppOfArity ``Trie.node 4 do return ← k t
  let v := t.getArg! 1
  let build (a : Expr) := withFrame (t.getArg! 2) fun l => withFrame t.appArg! fun r =>
    k (mkApp4 t.getAppFn (t.getArg! 0) a l r)
  unless v.isAppOfArity ``Option.some 2 do return ← build v
  withLocalDeclD `slot (t.getArg! 0) fun y => do
    let pf ← build (mkApp v.appFn! y)
    return mkApp (← mkLambdaFVars #[y] pf) v.appArg!

theorem takeCount (μ : Nat) (cd : Call) (c : Trie Nat) (r : Nat) (t : Cnd) :
    E.den μ cd (.op1 .iszero (.op1 .iszero t.word)) c r =
      if t.holds μ cd c r then 1 else 0 := by
  simp only [E.den, un, wiszero, (word_den μ cd c r t).1]
  split <;> simp [*]

theorem flipCount (n : Nat) {b : Nat} (h : n = b) :
    choose n 0 1 = choose b 0 1 := by rw [h]

private def skipRun (x h : Expr) : MetaM Expr := do
  let e := unfoldRun x ``Ap.run.eq_7
  let b ← eqRhs e
  let run := b.appFn!.appArg!
  return ← mkEqTrans e (mkAppN (mkConst ``skipped)
    #[run.getArg! 1,b.getArg! 2,run.getArg! 2,b.appArg!,run.getArg! 3,run.appArg!,h])

private def onceRun (x h : Expr) : MetaM Expr := do
  let e := mkApp2 (unfoldRun x ``replaceCount) (literalWord 1) h
  let a := x.getAppArgs
  let op := a[3]!.getAppArgs
  let u := mkAppN (mkConst ``runOnce) (a[:3].toArray ++ a[4:].toArray ++ op[1:4].toArray ++ op[5:].toArray)
  mkEqTrans e u

-- Separate the state-producing part from the common continuation. The
-- latter is compared once, even for several successive conditionals.
private def proveGuard (l r : Expr) (go : Expr → Expr → MetaM Expr) : MetaM Expr := do
  let joined := unfoldRun r ``runJoined
  let b ← eqRhs joined
  let choice := b.appFn!.appArg!
  let test := choice.getArg! 1
  let op := r.getArg! 3
  let mut init ← mkEqRefl l
  let mut first := l
  while (first.getArg! 3).isAppOf ``Ap.arr || (first.getArg! 3).isAppOf ``Ap.word do
    let step := unfoldRun first (if (first.getArg! 3).isAppOf ``Ap.arr then ``Ap.run.eq_3 else ``Ap.run.eq_2)
    init ← mkEqTrans init step
    first ← eqRhs step
  let both := first != l
  let flip := !both && (op.getArg! 1).isAppOf ``Ap.ret
  let a := r.getAppArgs
  let count := if flip then mkAppN (mkConst ``maskedCount) #[a[0]!,a[1]!,a[4]!,a[6]!,op.getArg! 0,literalWord 1]
    else mkAppN (mkConst ``takeCount) #[a[0]!,a[1]!,a[4]!,a[6]!,op.getArg! 0]
  let step ← eqRhs (unfoldRun first ``Ap.run.eq_7)
  let skip := fun (bind : Expr) => bind.appArg!.beta #[bind.appFn!.appArg!.appArg!]
  let finalBind ← if both then eqRhs (unfoldRun (skip step) ``Ap.run.eq_7) else pure step
  let mid := mkApp b.appFn! finalBind.appArg!
  let branch (yes : Bool) := withLocalDeclD `test (if yes then test else mkNot test) fun h => do
    let sel ← selectSide choice yes h
    let target := mkApp (mkApp b.appFn!.appFn! (← eqRhs sel)) mid.appArg!
    let n ← mkEqTrans count (← selectSide (← eqRhs count) yes h)
    let inv := mkApp3 (mkConst ``flipCount) (← inferType n).appFn!.appArg! (← eqRhs n) n
    let start ← if yes != flip then onceRun first n else skipRun first n
    let pf ← if !both && yes == flip then pure start else do
      let start ← if both && !yes then mkEqTrans start (← onceRun (← eqRhs start) inv) else pure start
      let run ← eqRhs start
      let arm ← go run.appFn!.appArg! target.appFn!.appArg!
      let k := fun s x y => do
        unless both && yes do return ← mkEqRefl x
        let h ← skipRun x inv
        -- Prove the repacked state equal before applying the continuation.
        -- Otherwise conversion can evaluate a whole chain of skipped loops.
        let b ← eqRhs (unfoldRun x ``Ap.run.eq_7)
        let init := b.appFn!.appArg!.appArg!
        let arg := b.appArg!
        let g ← mkEqRefl init
        let join := mkAppN (mkConst ``congrArg [1,1]) #[b.getArg! 1, ← inferType y, init, s, arg, g]
        let c ← go (arg.beta #[s]) y
        mkEqTrans h (← mkEqTrans join c)
      let he ← sameBindProof run target arm k
      mkEqTrans start he
    let back ← mkCongrFun (← mkCongrArg b.appFn!.appFn! sel) mid.appArg!
    mkLambdaFVars #[h] (← cutLink (← mkEq first mid) (← mkEqTrans pf (← mkEqSymm back)))
  let pf := mkAppN (mkConst ``Decidable.byCases [0]) #[test,← mkEq first mid,choice.getArg! 2,← branch true,← branch false]
  let pf ← mkEqTrans init pf
  return ← mkEqTrans pf (← mkEqTrans (← sameBindProof mid b (← mkEqRefl choice) (fun _ => go)) (← mkEqSymm joined))

-- Normalize the shape of scheduled inputs before comparing values read from
-- different frames. Direct conversion compares the entire pair of tries
-- for every lookup, even when only one captured slot is needed.
private partial def scheduleInput (e : Expr) : MetaM Expr := do
  let opaqueOps := [``bin, ``un, ``ter, ``stepOf, ``GetElem?.getElem!, ``Array.set!, ``Array.size,
    ``WOp.den, ``AOp.den]
  let v ← withCanUnfoldPred (fun _ c => pure (!opaqueOps.contains c.name)) (headForm e)
  if v.isAppOf ``GetElem?.getElem! || v.isAppOf ``Prod.mk || v.isAppOf ``List.cons || v.isAppOf ``bin || v.isAppOf ``stepOf then
    return mkApp2 v.appFn!.appFn! (← scheduleInput v.appFn!.appArg!) (← scheduleInput v.appArg!)
  if v.isAppOf ``un || v.isAppOf ``Except.ok then return mkApp v.appFn! (← scheduleInput v.appArg!)
  return v

/-- Compare runs in their actual frames. Renaming and packing reduce by
    conversion. Only changed turns, joins and continuations need proofs. -/
partial def scheduleProof (l r : Expr) : MetaM Expr := do
  if l == r then return ← mkEqRefl l
  let go := scheduleProof
  let x := l.getArg! 3
  let y := r.getArg! 3
  if y.isAppOf ``Ap.join && !x.isAppOf ``Ap.join then
    if (y.getArg! 1).isAppOf ``Ap.arr then
      if let some packed := consumerJoin? y then
        let mid := mkAppN r.getAppFn (r.getAppArgs.set! 3 packed)
        return ← mkEqTrans (← proveGuard l mid go) (← go mid r)
    if l.getArg! 4 == r.getArg! 4 && l.getArg! 5 == r.getArg! 5 then
      return ← withFrame (r.getArg! 4) fun c => withFrame (r.getArg! 5) fun ac => do
        let frame (z : Expr) := mkAppN z.getAppFn ((z.getAppArgs.set! 4 c).set! 5 ac)
        cutLink (← mkEq (frame l) (frame r)) (← proveGuard (frame l) (frame r) go)
    return ← cutLink (← mkEq l r) (← proveGuard l r go)
  if x.isAppOf ``Ap.ret then
    let a := unfoldRun l ``Ap.run.eq_1
    let b := unfoldRun r ``Ap.run.eq_1
    let v ← scheduleInput (← eqRhs a)
    return mkAppN (mkConst ``Eq.trans [1]) #[← inferType l, l, v, r, a, ← mkEqSymm b]
  if x.isAppOf ``Ap.arr && y.isAppOf ``Ap.loop then
    let len := (x.getArg! 1).getArg! 0
    let n := mkAppN (mkConst ``E.den) #[l.getArg! 0,l.getArg! 1,len,l.getArg! 4,l.getArg! 6]
    let loop ← eqRhs (unfoldRun l ``Ap.run.eq_3)
    return ← bufferProof n (← eqRhs (unfoldRun loop ``Ap.run.eq_7)) (← eqRhs (unfoldRun r ``Ap.run.eq_7)) go
  let equation (z : Expr) := Id.run do
    let a := z.getAppArgs
    let op := a[3]!
    if op.isAppOf ``Ap.req then
      let name := if (op.getArg! 0).isConstOf ``Bool.true then ``Ap.run.eq_4 else ``Ap.run.eq_5
      return mkAppN (mkConst name) (a[:3].toArray ++ a[4:].toArray ++ op.getAppArgs[1:].toArray)
    return unfoldRun z (if op.isAppOf ``Ap.arr then ``Ap.run.eq_3 else if op.isAppOf ``Ap.word then ``Ap.run.eq_2
      else if op.isAppOf ``Ap.join then ``runJoined else if op.isAppOf ``Ap.call then ``Ap.run.eq_8 else ``Ap.run.eq_7)
  let e := equation l
  let f := equation r
  let b ← eqRhs e
  let c ← eqRhs f
  let finish := fun pf => do mkEqTrans e (← mkEqTrans pf (← mkEqSymm f))
  if b.isAppOf ``Ap.run then
    -- Compare each store once. Otherwise conversion of a later lookup
    -- retries equality of both complete tries at every nested word read.
    let slot := if x.isAppOf ``Ap.word then 4 else 5
    let put := c.getArg! slot
    let val := (b.getArg! slot).appArg!
    if val == put.appArg! then return ← finish (← go b c)
    let witness ← scheduleInput ((← unfoldDefinition? val).getD val)
    let update (v : Expr) := mkAppN c.getAppFn (c.getAppArgs.set! slot (mkApp put.appFn! v))
    let fn ← withLocalDeclD `v (← inferType val) fun v => mkLambdaFVars #[v] (update v)
    let h := mkAppN (mkConst ``congrArg [1,1]) #[← inferType val,← inferType c,val,put.appArg!,fn,← mkEqRefl witness]
    -- Generalize the common store while comparing the rest of the run.
    -- Otherwise conversion can re-evaluate all preceding arithmetic at each read.
    let pr ← withLocalDeclD `value (← inferType val) fun v => do
      let left := mkAppN b.getAppFn (b.getAppArgs.set! slot (mkApp (b.getArg! slot).appFn! v))
      mkLambdaFVars #[v] (← go left (update v))
    return ← finish (← mkEqTrans (mkApp pr val) h)
  if b.isAppOf ``_root_.ite then
    let branch := fun (u v : Expr) => if u.isAppOf ``Ap.run then go u v else mkEqRefl u
    return ← finish (← mkCongr (← mkCongrArg b.appFn!.appFn! (← branch (b.getArg! 3) (c.getArg! 3)))
      (← branch b.appArg! c.appArg!))
  let u := b.appFn!.appArg!
  let v := c.appFn!.appArg!
  if x.isAppOf ``Ap.loop then
    let h ← withLocalDeclD `s (b.getArg! 1) fun s => do
      mkLambdaFVars #[s] (← go (b.appArg!.beta #[s]) (c.appArg!.beta #[s]))
    let reflInput (e : Expr) := do mkEqRefl (← scheduleInput e)
    let hf ← if x.getArg! 6 == y.getArg! 6 then do
      let cap := fun (x : Expr) => (x.getArg! 2).bindingBody!.bindingBody!.getArg! 4
      let capt := fun x => (cap x).appArg!.appArg!
      let w := fun x => (capt x).appFn!.appArg!.appArg!
      let ar := fun x => (capt x).appArg!.appArg!
      let frame := (u.getArg! 2).bindingBody!.bindingBody!.getAppArgs
      pure (mkAppN (mkConst ``sameTurn) #[frame[0]!,frame[1]!,frame[2]!,frame[3]!, (cap u).appArg!.getArg! 0,
        u.getArg! 3,v.getArg! 3,w u,w v,ar u,ar v,(capt u).appArg!.appFn!.appArg!, ← reflInput (u.getArg! 3),
        ← reflInput (w u),← reflInput (ar u)])
    else
      withLocalDeclD `t (mkConst ``Nat) fun t => withLocalDeclD `s (b.getArg! 1) fun s => do
        let turn ← go ((u.getArg! 2).beta #[t,s]) ((v.getArg! 2).beta #[t,s])
        mkAppM ``funext #[← mkLambdaFVars #[t] (← mkAppM ``funext #[← mkLambdaFVars #[s] turn])]
    return ← finish (mkAppN (mkConst ``sameLoop) #[b.getArg! 1,b.getArg! 2,u.getArg! 2,v.getArg! 2,
      u.getArg! 3,v.getArg! 3,u.appArg!,v.appArg!,b.appArg!,c.appArg!,hf,
      ← reflInput (u.getArg! 3),← reflInput u.appArg!,h])
  if x.isAppOf ``Ap.join && x.getArg! 3 != y.getArg! 3 then
    -- Only a pure word consumer moves into the arms.
    let a ← eqRhs (unfoldRun l ``Ap.run.eq_6)
    let d ← eqRhs (unfoldRun r ``Ap.run.eq_6)
    return ← mkCongr (← mkCongrArg a.appFn!.appFn! (← mkEqRefl (d.getArg! 3))) (← mkEqRefl d.appArg!)
  -- Rebuilding identical inputs can force the kernel to reduce the
  -- whole frame table when checking the continuation.
  let hu ← if u == v then mkEqRefl u
    else if x.isAppOf ``Ap.join then
      mkCongr (← mkCongrArg u.appFn!.appFn! (← go (u.getArg! 3) (v.getArg! 3))) (← go u.appArg! v.appArg!)
    else mkEqRefl (mkApp2 u.appFn!.appFn! (← scheduleInput u.appFn!.appArg!) (← scheduleInput u.appArg!))
  finish (← sameBindProof b c hu (fun _ => go))

private def expandRun (x : Expr) : MetaM (Expr × Expr) := do
  let y := mkAppN x.getAppFn (x.getAppArgs.set! 3 (← headForm (x.getArg! 3)))
  withLocalDeclD `body (mkConst ``Ap) fun p => do
    let f ← mkLambdaFVars #[p] (mkAppN x.getAppFn (x.getAppArgs.set! 3 p))
    return (y,mkAppN (mkConst ``congrArg [1,1]) #[mkConst ``Ap,← inferType x,x.getArg! 3,y.getArg! 3,f,← mkEqRefl (y.getArg! 3)])

elab "schedule_eq " n:ident " : " t:term : command => do
  let (type,value) ← liftTermElabM do
    let type ← instantiateMVars (← elabType t)
    forallTelescope type fun xs body => do
      let some (_,l,r) := body.eq? | throwError "expected equality"
      let (x,h) ← expandRun l
      let (y,g) ← expandRun r
      let pf ← mkEqTrans h (← mkEqTrans (← scheduleProof x y) (← mkEqSymm g))
      return (type,← mkLambdaFVars xs pf)
  if let some ex ← liftCoreM <| addWithin (.thmDecl { name := (← getCurrNamespace) ++ n.getId, levelParams := [], type, value }) then throw ex

/-- Match the word arguments of a retained helper, including the
    interpreter’s zero default for a missing argument. -/
def withArg (ws : List Nat) (k : Nat → List Nat → May Nat) : May Nat :=
  match ws with
  | [] => k 0 []
  | x :: xs => k x xs

def frame (F : AFns) (i : Nat) (f : List Nat → May Nat) : AFns :=
  fun j ks ws as_ =>
    if Nat.beq j i then
      match ks with
      | [false] => f ws
      | ks => F j ks ws as_
    else F j ks ws as_

private partial def expandFrame (e : Expr) : MetaM Expr := do
  if e.isAppOf ``afnsOf then return e
  let some x ← unfoldDefinition? e | return e
  unless x.isAppOfArity ``frame 3 do return e
  return mkApp3 x.getAppFn (← expandFrame (x.getArg! 0)) (x.getArg! 1) x.appArg!

/-- Check the caller with scalar implementations abstracted. Each
    replacement has its own proof against the actual function table.
    Reinstantiation happens only after the caller equation checks. -/
private def abstractFrames (x src : Expr) (caller : Name := .anonymous) : MetaM Expr := do
  if !(adder.scalarFrames.get (← getOptions)) then return ← linkPure x src
  let fs ← expandFrame (x.getArg! 2)
  let env ← getEnv
  let opts ← getOptions
  let cs := fs.getUsedConstants.filter fun c => plainFn.hasTag env c && !expandAt opts c none caller
  let params := cs.map fun c => (c,fun _ => return (← getConstInfo c).type)
  withLocalDeclsD params fun xs => do
    let sub := fun (e : Expr) => e.replace fun t => do
      let c ← t.constName?
      xs[cs.idxOf c]?
    let lhs := mkAppN x.getAppFn (x.getAppArgs.set! 2 (sub fs))
    let rhs := sub src
    let pr ← linkPure lhs rhs
    let th ← cutLink (← mkEq lhs rhs) pr
    return th.replaceFVars xs (cs.map (mkConst ·))

def linkId (lhs rhs : Expr) (caller : Name := .anonymous) : MetaM Expr := do
  let proof ← inlineLink rhs (mkRawNatLit 0) caller
  let proof ← cutLink (← inferType proof) proof
  let some (_, src, _) := (← inferType proof).eq? | return proof
  let hasTests := src.isAppOfArity ``_root_.ite 5
  let used := src.getUsedConstants
  unless hasTests || src.getAppFn.isFVar || used.contains ``Bind.bind || used.contains ``Except.bind ||
      used.contains ``loopId || used.contains ``loopExc || used.contains ``Option do return proof
  let x := mkAppN lhs.getAppFn (lhs.getAppArgs.set! 3 (← headForm (lhs.getArg! 3)))
  let pr ← abstractFrames x src caller

  let args := lhs.getAppArgs
  return mkAppN (mkConst ``Ap.linkCore)
    (args ++ #[x.getArg! 3, src, rhs, ← mkEqRefl (x.getArg! 3), pr, proof])

/-- Array programs need the helper equations up front. Trying reflexivity
    on two different loop interpreters can unroll a closed iteration
    count before ever reaching the first mismatched projection. Other
    source links keep their cheap reflexivity fast path. -/
elab "kernel_rfl " n:ident " : " t:term : command => do
  let (type, value, array, kept, supported) ← liftTermElabM do
    let type ← instantiateMVars (← elabType t)
    forallTelescope type fun xs body => do
      let some (α, lhs, _) := body.eq? | throwError "not an equation: {body}"
      let array := lhs.isAppOf ``Ap.run
      -- A retained helper (Ap.call) still has its source bind outside
      -- the call. Try conversion before distributing it into the callee.
      let kept ← if array && (lhs.getArg! 2).isAppOfArity ``afnsOf 5 then
        pure ((← headForm ((lhs.getArg! 2).getArg! 2)).isAppOf ``List.cons)
      else pure false
      return (type, ← mkLambdaFVars xs (mkApp2 (mkConst ``Eq.refl [← getLevel α]) α lhs),
        array, kept, array || lhs.isAppOf ``Dp.run || lhs.isAppOf ``Prog.den || lhs.isAppOf ``Prog.out)
  let name := (← getCurrNamespace) ++ n.getId
  if !array || (kept && !adder.scalarFrames.get (← getOptions)) then
    let saved ← get
    let some ex ← liftCoreM <| addWithin (.thmDecl { name, levelParams := [], type, value }) | return
    unless supported do throw ex
    set saved
  let proof ← liftTermElabM <| forallTelescope type fun xs body => do
    let some (_, lhs, rhs) := body.eq? | throwError "expected a source equation"
    mkLambdaFVars xs (← if array then linkId lhs rhs else inlineLink rhs (lhs.getArg! 0))
  if let some e ← liftCoreM <| addWithin (.thmDecl { name, levelParams := [], type, value := proof }) then throw e

/-- Interpret just the next frame against the already checked prefix. -/
def extendTable (μ : Nat) (cd : Call) (F : AFns) (i : Nat) (entry : List Bool × Ap) : AFns :=
  afnsOf μ cd [entry] i F

theorem extendRun (μ : Nat) (cd : Call) (F : AFns) (i : Nat) (entry : List Bool × Ap)
    (ks : List Bool) (ws : List Nat) (as_ : List (Array Nat)) :
    extendTable μ cd F i entry i ks ws as_ =
      entry.2.run μ cd F (bindL entry.1 0 ws as_ (.nil, .nil)).1
        (bindL entry.1 0 ws as_ (.nil, .nil)).2 0 (StK ks)
        (fun vals c ac => .ok (packV μ cd ks vals c ac 0)) := by
  cases entry
  simp only [extendTable, afnsOf, Nat.beq_refl, Bool.cond_true]

def sourceTable (F : AFns) (i : Nat) (rk : List Bool)
    (f : List Nat → List (Array Nat) → May (StK rk)) : AFns :=
  fun j ks ws as_ =>
    if j = i then
      if h : rk = ks then h ▸ f ws as_ else F j ks ws as_
    else F j ks ws as_

theorem sourceTable_eq (F : AFns) (i : Nat) (rk : List Bool)
    (f : List Nat → List (Array Nat) → May (StK rk))
    (hf : ∀ ws as_, F i rk ws as_ = f ws as_) : sourceTable F i rk f = F := by
  funext j ks ws as_
  unfold sourceTable
  split
  · subst j
    split
    · subst ks
      exact (hf ws as_).symm
    · rfl
  · rfl

theorem nextFrame (μ : Nat) (cd : Call) (i : Nat) (F G H : AFns)
    (xs : List (List Bool × Ap)) (x : List Bool × Ap) (ys : List (List Bool × Ap))
    (he : xs = x :: ys) (hg : G = extendTable μ cd F i x)
    (hf : afnsOf μ cd xs i F = H) : afnsOf μ cd ys (i+1) G = H := by
  subst xs G
  cases x
  exact hf

def takeArg {α : Type} (ws : List Nat) (k : Nat → List Nat → α) : α :=
  match ws with
  | [] => k 0 []
  | x :: xs => k x xs

theorem takeArg_eq {α : Type} (ws : List Nat) (k : Nat → List Nat → α) :
    takeArg ws k = k (nth ws 0) ws.tail := by cases ws <;> rfl

def padArgs : List Bool → List Nat → List Nat
  | [], _ => []
  | true :: ks, ws => padArgs ks ws
  | false :: ks, ws => nth ws 0 :: padArgs ks ws.tail

theorem bindL_pad (pk : List Bool) (ws : List Nat) (as_ : List (Array Nat)) (i : Nat) (p : Trie Nat × Trie (Array Nat)) :
    bindL pk i (padArgs pk ws) as_ p = bindL pk i ws as_ p := by
  induction pk generalizing ws as_ i p with
  | nil => rfl
  | cons k ks ih =>
    cases k
    · rw [bindL_word, bindL_word ks i ws, padArgs]
      exact ih _ _ _ _
    · simp only [bindL,padArgs,ih]

-- A caller may request any result mask, even one unrelated to the frame's
-- signature. Compare both projections before unpacking that symbolic mask.
private def projectVals (μ : Nat) (cd : Call) (vs : List Val) (w : Trie Nat) (a : Trie (Array Nat)) :=
  vs.map fun v => (v.wd μ cd w 0, v.ad a)

private def unpackVals : (ks : List Bool) → List (Nat × Array Nat) → StK ks
  | [], _ => ()
  | [true], vs => (vs.headD (0,#[])).2
  | [false], vs => (vs.headD (0,#[])).1
  | true :: k :: ks, vs => ((vs.headD (0,#[])).2, unpackVals (k :: ks) vs.tail)
  | false :: k :: ks, vs => ((vs.headD (0,#[])).1, unpackVals (k :: ks) vs.tail)

private theorem unpack_project (μ : Nat) (cd : Call) (vs : List Val) (w : Trie Nat)
    (a : Trie (Array Nat)) (ks : List Bool) :
    unpackVals ks (projectVals μ cd vs w a) = packV μ cd ks vs w a 0 := by
  induction ks generalizing vs with
  | nil => rfl
  | cons k ks ih =>
    cases ks with
    | nil => cases k <;> cases vs <;> rfl
    | cons k' ks =>
      cases k <;> cases vs <;> first | exact congrArg (Prod.mk _) (ih []) | exact congrArg (Prod.mk _) (ih _)

/-- Frame equality is parametric in the preceding functions and the result
    kinds requested by a caller. Pad missing words so bindL reduces even
    for a symbolic argument list. -/
theorem scheduleCons (μ : Nat) (cd : Call) (pk : List Bool) (a b : Ap)
    (xs ys : List (List Bool × Ap))
    (head : ∀ (F : AFns) ws ars,
      a.run μ cd F (bindL pk 0 (padArgs pk ws) ars (.nil,.nil)).1
        (bindL pk 0 (padArgs pk ws) ars (.nil,.nil)).2 0 (List (Nat × Array Nat))
        (fun vs w ar => .ok (projectVals μ cd vs w ar)) =
      b.run μ cd F (bindL pk 0 (padArgs pk ws) ars (.nil,.nil)).1
        (bindL pk 0 (padArgs pk ws) ars (.nil,.nil)).2 0 (List (Nat × Array Nat))
        (fun vs w ar => .ok (projectVals μ cd vs w ar)))
    (tail : afnsOf μ cd xs = afnsOf μ cd ys) :
    afnsOf μ cd ((pk,a)::xs) = afnsOf μ cd ((pk,b)::ys) := by
  funext i F
  simp only [bindL_pad] at head
  rw [afnsOf, afnsOf, tail]
  congr 1
  funext j ks ws ars
  have h := congrArg (fun x => Except.bind x (fun vs => Except.ok (unpackVals ks vs))) (head F ws ars)
  rw [afterRun, afterRun] at h
  simp only [Except.bind, unpack_project] at h
  rw [h]

private partial def scheduleFrames (m cd xs ys : Expr) : MetaM Expr := do
  if xs == ys then return ← mkEqRefl (mkApp3 (mkConst ``afnsOf) m cd xs)
  let a := xs.getArg! 1
  let b := ys.getArg! 1
  let rule := mkAppN (mkConst ``scheduleCons) #[m,cd,a.getArg! 2,a.appArg!,b.appArg!,xs.appArg!,ys.appArg!]
  let head ← forallTelescope (← inferType rule).bindingDomain! fun vs eq => do
    let some (_,l,r) := eq.eq? | throwError "expected frame equation"
    mkLambdaFVars vs (← scheduleProof l r)
  return mkApp2 rule head (← scheduleFrames m cd xs.appArg! ys.appArg!)

elab "schedule_frames% " : term <= expected => do
  let some (_,l,r) := expected.eq? | throwError "expected function table equality"
  let h ← scheduleFrames (l.getArg! 0) (l.getArg! 1) (← headForm (l.getArg! 2)) (← headForm (r.getArg! 2))
  return h

theorem extend_eq (μ : Nat) (cd : Call) (i : Nat) (F : AFns) (entry : List Bool × Ap)
    (rk : List Bool) (f : List Nat → List (Array Nat) → May (StK rk))
    (pack : List Nat → List Nat) (he : pack = padArgs entry.1)
    (hf : ∀ ws as_, extendTable μ cd F i entry i rk (pack ws) as_ = f ws as_) :
    sourceTable (extendTable μ cd F i entry) i rk f = extendTable μ cd F i entry := by
  subst pack
  apply sourceTable_eq
  intro ws as_
  rw [← hf]
  cases entry
  simp only [extendTable,afnsOf,Nat.beq_refl,Bool.cond_true,bindL_pad]

private partial def expandSources (e : Expr) : MetaM (Expr × Array Name) := do
  if e.isConstOf ``noAFns then return (e, #[])
  let some x ← unfoldDefinition? e | return (e, #[])
  if x.isAppOfArity ``sourceTable 4 then
    let (prev,names) ← expandSources (x.getArg! 0)
    let env ← getEnv
    let helpers := x.appArg!.getUsedConstants.filter fun c => plainFn.hasTag env c
    return (mkAppN x.getAppFn (x.getAppArgs.set! 0 prev), names ++ helpers)
  if x.isAppOfArity ``extendTable 5 then
    let (prev,names) ← expandSources (x.getArg! 2)
    return (mkAppN x.getAppFn (x.getAppArgs.set! 2 prev), names)
  return (e,#[])

private partial def exposeHelpers (env : Environment) (cs : Array Name) (e : Expr) : Expr :=
  e.replace fun x => do
    let c ← x.constName?
    _root_.guard (!cs.contains c && !ofLean env c && !(`Adder).isPrefixOf c)
    let .defnInfo d ← env.find? c | none
    _root_.guard (d.levelParams.isEmpty && !d.value.getUsedConstants.contains c)
    let v := exposeHelpers env cs d.value
    _root_.guard (v.getUsedConstants.any cs.contains)
    some v

-- For a scalar table, check the lookup with the selected program
-- abstracted. Otherwise kernel conversion can evaluate its entire loop.
private def scalarLookup (lhs : Expr) : MetaM (Option Expr) := do
  let args := lhs.getAppArgs
  let fn ← expandFrame (mkAppN lhs.getAppFn (args.extract 0 (args.size - 4)))
  let some table := fn.find? (·.isAppOfArity ``afnsOf 5) | return none
  let fs := table.getArg! 2
  let some (ty, entries) := (← headForm fs).listLit? | return none
  let i ← closed Nat args[args.size - 4]!
  let some entry := entries[i]? | return none
  withLocalDeclD `program (mkConst ``Ap) fun p => do
    let xs ← mkListLit ty (entries.set i (mkApp entry.appFn! p))
    let table' := fn.replace fun e => if e == fs then some xs else none
    let call := mkAppN table' (args.extract (args.size - 4) args.size)
    let run ← withCanUnfoldPred (fun _ c => pure (c.name != ``Ap.run)) (headForm call)
    let h ← cutLink (← mkEq call run) (← mkEqRefl run)
    return some (h.replaceFVar p entry.appArg!)

-- Expose the selected table entry and the helper being proved. Keep
-- earlier helpers opaque and stop before evaluating a literal loop.
private def linkFrame (lhs src : Expr) (caller : Name := .anonymous) : MetaM Expr := do
  let env ← getEnv
  if (src.find? fun e => e.isApp && e.getAppFn.isFVar).isSome ||
      usesOp env src (fun n => n.getPrefix == `Adder.Core || [``loopExc, ``loopId, ``_root_.ite, ``Bind.bind, ``Except.bind].contains n) then
    -- Expose the table lookup by its equation. A direct comparison
    -- against Ap.run can evaluate the loop before unfolding the table.
    let lookup ← if lhs.isAppOfArity ``extendTable 9 then
        pure (some (mkAppN (mkConst ``extendRun) (lhs.getAppArgs.eraseIdx! 5)))
      else scalarLookup lhs
    let run ← match lookup with
      | some h => pure (← inferType h).appArg!
      | none => withCanUnfoldPred (fun _ c => pure (c.name != ``Ap.run)) (headForm lhs)
    if run.isAppOfArity ``Ap.run 9 then
      let ok := src.isAppOf ``Except.ok
      let fn := if ok then src.appArg! else src
      let body := (← unfoldDefinition? fn).getD fn
      let pr ← linkId run (if ok then mkApp src.appFn! body else body) caller
      if let some h := lookup then return ← mkEqTrans h pr
      return pr
  if usesOp env src isPrecompileCall then return ← inlineLink src (mkRawNatLit 0) caller
  mkEqRefl src

elab "frame_body " n:ident caller:str " : " t:term : command => do
  let (type, value) ← liftTermElabM do
    let type ← instantiateMVars (← elabType t)
    forallTelescope type fun ys eq => do
      let some (_,lhs,rhs) := eq.eq? | throwError "expected frame equation"
      let top := lhs.isAppOf ``Ap.run
      let (f,cs) ← expandSources (if top then lhs.getArg! 2 else mkApp lhs.getAppFn (lhs.getArg! 0))
      let l := if top then mkAppN lhs.getAppFn (lhs.getAppArgs.set! 2 f)
               else mkAppN f (lhs.getAppArgs.extract 1 lhs.getAppNumArgs)
      -- Leave selected leaves concrete on both sides of this equation.
      -- Their other callers may still use the shared source table entry.
      let opts ← getOptions
      let caller := caller.getString.toName
      let cs := cs.filter fun c => !expandAt opts c none caller
      let r := exposeHelpers (← getEnv) cs rhs
      let params := cs.map fun c => (c,fun _ => return (← getConstInfo c).type)
      withLocalDeclsD params fun xs => do
        let sub := fun (e : Expr) => e.replace fun t => do
          let c ← t.constName?
          xs[cs.idxOf c]?
        -- Precompile matches and binds around failures need the same
        -- conversion as kernel_rfl, after abstracting earlier frames.
        let src := sub r
        let pr ← if top then linkId (sub l) src caller else linkFrame (sub l) src caller
        let h ← cutLink (← mkEq (sub l) src) pr
        return (type, ← mkLambdaFVars ys (h.replaceFVars xs (cs.map (mkConst ·))))
  if let some e ← liftCoreM <| addWithin (.thmDecl { name := (← getCurrNamespace) ++ n.getId, levelParams := [], type, value }) then throw e

theorem frame_eq (F : AFns) (i : Nat) (f : List Nat → May Nat)
    (hf : ∀ ws as_, F i [false] ws as_ = f ws) : frame F i f = F := by
  funext j ks ws as_
  unfold frame
  split
  · rename_i he
    cases Nat.eq_of_beq_eq_true he
    cases ks with
    | nil => rfl
    | cons k ks =>
      cases k <;> cases ks <;> first | rfl | exact (hf ws as_).symm
  · rfl

private def finishFrame (g : MVarId) : MetaM Unit := g.withContext do
  let some (_,lhs,rhs) := (← g.getType).eq? | throwError "expected frame equation"
  g.assign (← linkFrame lhs (← headForm rhs))

private def closeFrame (g : MVarId) (ws : FVarId) : Nat → MetaM Unit
  | 0 => finishFrame g
  | k+1 => g.withContext do
    for sub in ← g.cases ws do
      if sub.fields.isEmpty then finishFrame sub.mvarId
      else closeFrame sub.mvarId sub.fields.back!.fvarId! k

elab "frame_refl " arity:num : tactic => do
  let (xs,g) ← (← Tactic.getMainGoal).introN 2
  closeFrame g xs[0]! arity.getNat
  Tactic.replaceMainGoal []

/-- Rewrite the frame table before applying it. Unifying runs of two
    different tables can evaluate the entire entry during elaboration. -/
theorem linkScheduled (m : Nat) (cd : Call) (body : Ap) (fns rawFns : List (List Bool × Ap))
    (v : May (List Nat)) (h : afnsOf m cd fns = afnsOf m cd rawFns)
    (link : Ap.run m cd (afnsOf m cd rawFns 0 noAFns) body .nil .nil 0 (List Nat)
      (fun vals c _ => .ok (wds m cd vals c 0)) = v) :
    Ap.run m cd (afnsOf m cd fns 0 noAFns) body .nil .nil 0 (List Nat)
      (fun vals c _ => .ok (wds m cd vals c 0)) = v := by
  rw [h, link]

end Adder.Read
