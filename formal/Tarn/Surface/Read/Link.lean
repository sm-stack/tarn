/-
Link source terms and retained helpers to their original interpreter runs.
-/
import Tarn.Surface.Read.Program
import Tarn.Surface.Read.Transform

namespace Tarn.Read

open Lean Meta Elab Term Command

register_option tarn.kernelHeartbeats : Nat := {
  defValue := 200000
  descr := "how much work Lean's kernel may do over one equation of `kernel_rfl` before it is given up, in the thousands of `maxHeartbeats`"
}

/-- Bound the work of checking a single source equation, including user
    definitions whose reduction cost is unknown to the reader. The kernel
    can count on from one check to the next in a thread, so each equation has
    a thread of its own. The count is then of this equation alone, and neither
    the machine nor its load changes it. -/
def addWithin (decl : Declaration) : CoreM (Option Exception) := do
  let limit := tarn.kernelHeartbeats.get (← getOptions)
  let env ← getEnv
  let check : CoreM Unit :=
    withOptions (fun o => maxHeartbeats.set (Elab.async.set o false) limit) <| addDecl decl
  let (used, failed) ← fun ctx state => do
    -- An interruption is no error `try` catches in `CoreM`: it is caught one monad down.
    let act : BaseIO (Nat × Option Exception) := do
      let r ← (check ctx state).toBaseIO
      return (← IO.getNumHeartbeats, match r with | .ok _ => none | .error e => some e)
    IO.wait (← BaseIO.asTask act (prio := .dedicated))
  -- What the command as a whole may use counts it too.
  IO.addHeartbeats used
  let some e := failed | return none
  if e.isInterrupt then throw e
  if (← e.toMessageData.toString).startsWith "(kernel) deterministic timeout" then
    setEnv env
    let count := if limit % 1000 == 0 then s!"{limit / 1000} million" else s!"{limit} thousand"
    throwError "Lean's kernel did not finish an equation in {count} heartbeats {""
      }(`set_option tarn.kernelHeartbeats`). Try splitting the function into smaller `internal` helpers."
  return some e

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

def inlineLink (rhs primary : Expr) (caller : Name := .anonymous) (closedCaller := false) : MetaM Expr := do
  let env ← getEnv
  let mut rules : SimpTheorems := {}
  for lemma in [``Surface.Pure.runPure, ``Surface.Pure.runIf, ``Surface.Pure.runBind, ``Surface.Pure.runThrow,
      ``bindOk, ``bindError, ``hashSuffix, ``bind_assoc, ``pure_bind, ``idBind, ``bindIf, ``pureStepIf, ``Nat.beq_eq, ``Nat.beq_eq_true_eq, ``chooseEq,
      ``chooseNe, ``chooseLt, ``chooseLe, ``raiseBind, ``testNot, ``decide_eq_true_eq, ``Bool.not_eq_true, ``decide_eq_false_iff_not] do
    rules ← rules.addConst lemma
  -- Keep reads shared when proving a caller against a frame table.
  -- With no retained frames, reduce pure binds before kernel conversion.
  let resume := if closedCaller then ``resumeContext else ``resumePure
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
      -- Imported calldata and arithmetic folds can hide the very countdown
      -- that the imperative reader has turned into an Ap loop.
      let countdown := mod.getRoot == `Tarn && primary == mkRawNatLit 0 && c != ``iterate &&
        (env.find? c).any fun info => info.value?.any fun v => v.getUsedConstants.contains ``iterate
      if !countdown && ![`Tarn.Surface.PreludeSpec, `Tarn.Prelude, `Tarn.Precompiles].contains mod &&
          [`Init, `Std, `Lean, `Tarn].contains mod.getRoot then continue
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
    let localLoop := !tarn.closedFrames.get (← getOptions) &&
      info.value.getUsedConstants.contains ``Core.forLoop
    if !record && !localLoop && tarn.scalarFrames.get (← getOptions) && plainFn.hasTag env c &&
        !(structured && info.value.getUsedConstants.any (·.getPrefix == `Tarn.Core)) &&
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
    if e.isAppOfArity ``_root_.Pure.pure 4 && (e.getArg! 0).isConstOf ``Id then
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
    if primary == mkRawNatLit 0 && e.isAppOfArity ``iterateBy 5 then
      return ← byDef (← withTransparency .all (unfoldDefinition e))
    if e.isAppOfArity ``Surface.foldRange 5 ||
        (primary == mkRawNatLit 0 && e.isAppOfArity ``iterate 4 && ((e.getArg! 1).hasFVar || !known (e.getArg! 1))) then
      let lemma := if e.isAppOf ``iterate then ``iterate_range else ``foldRange_core
      let pr := mkAppN (mkConst lemma) e.getAppArgs
      return .visit {expr := (← inferType pr).appArg!, proof? := some pr}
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
      if val.isAppOfArity ``_root_.ite 5 && (← isArrM ty) then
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

theorem pureBind {α β : Type} (x : May α) (v : α) (k : α → May β) (h : x = .ok v) :
    Except.bind x k = k v := by rw [h]; rfl

/-- Link the continuation of a bound value, with the bind as a step of the
    proof. Without the step the kernel has to find that `bind (pure v) k` is
    `k v` and first compares the calls of the one with those of the other, one
    call out of line. Each call then doubles the work. -/
private def passPure (src : Expr) (go : Expr → MetaM Expr) : MetaM Expr := do
  let x := src.getArg! 3
  let step := mkAppN (mkConst ``pureBind) #[src.getArg! 1,src.getArg! 2,x,x.appArg!,src.appArg!,← mkEqRefl x]
  mkEqTrans (← go (src.appArg!.beta #[x.appArg!])) (← mkEqSymm step)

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
    if x.isAppOfArity ``_root_.Pure.pure 4 || x.isAppOfArity ``Except.ok 3 then
      return ← passPure src (linkTests lhs)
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
      if e.isAppOfArity ``encTurn 4 && (e.appArg!.isAppOfArity ``_root_.Pure.pure 4 || e.appArg!.isAppOfArity ``Except.ok 3) then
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
      -- Inlining a helper can leave source metadata around a turn's final choice.
      if (e.isAppOfArity ``encStep 4 || e.isAppOfArity ``encTurn 4) && e.appArg!.consumeMData.isAppOfArity ``_root_.ite 5 then
        let x := e.appArg!.consumeMData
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
      let step ← withCanUnfoldPred (fun _ c => pure (![ ``Bind.bind, ``Except.bind, ``_root_.ite, ``_root_.Pure.pure,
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
    if x.isAppOfArity ``_root_.Pure.pure 4 || x.isAppOfArity ``Except.ok 3 then
      return ← passPure src (linkPure lhs)
  if !containsLoop src && !src.getUsedConstants.contains ``Bind.bind &&
      !src.getUsedConstants.contains ``loopId then return ← linkTests lhs src
  unless src.isAppOf ``Bind.bind || src.isAppOf ``Except.bind || src.isAppOf ``_root_.ite || src.isAppOf ``encStep || src.isAppOf ``encTurn do
    let v ← withCanUnfoldPred (fun _ c => pure (![ ``Bind.bind, ``_root_.ite, ``loopExc, ``loopId, ``_root_.Pure.pure, ``Except.ok ].contains c.name)) (headForm src)
    if v != src then return ← linkPure lhs v
  if src.isAppOfArity ``Bind.bind 6 && !(src.getArg! 4).isAppOf ``loopExc then
    let x := src.getArg! 4
    let v ← withCanUnfoldPred (fun _ c => pure (![ ``Bind.bind, ``_root_.ite, ``loopExc, ``loopId, ``_root_.Pure.pure, ``Except.ok ].contains c.name)) (headForm x)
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
  if src.isAppOfArity ``Bind.bind 6 && ((src.getArg! 4).isAppOfArity ``_root_.Pure.pure 4 || (src.getArg! 4).isAppOfArity ``Except.ok 3) then
    let a := (src.getArg! 4).appArg!
    let pr ← linkPure lhs (mkApp src.appArg! a).headBeta
    if tarn.scalarFrames.get (← getOptions) then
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
    let frames := tarn.scalarFrames.get (← getOptions)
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
          if tarn.scalarFrames.get (← getOptions) then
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
    -- A retained fallible call is opaque on both sides. Match its result
    -- once, then link the loops in its success continuation.
    if t.getAppFn.isFVar && (src.isAppOfArity ``Bind.bind 6 || src.isAppOfArity ``Except.bind 5) then
      return ← sameBindProof b src (← mkEqRefl t) (fun _ => linkPure)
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
    let pr ← if tarn.scalarFrames.get (← getOptions) then cutLink (← mkEq rest body) pr else pure pr
    return (← mkLambdaFVars #[x] body, ← mkLambdaFVars #[x] pr)
  let h ← matchArgs (loop.getArg! 2) (mkApp enc loop.appArg!)
  let bind := (← inferType h).appArg!
  let pr ← mkEqTrans h (mkAppN (mkConst ``bindEncoded) #[loop.getArg! 0, run.getArg! 1, b.getArg! 2, enc,
    bind.appFn!.appArg!, loop, b.appArg!, l, eq, cont])
  return pr

end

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
  if !(tarn.scalarFrames.get (← getOptions)) then return ← linkPure x src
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

def linkId (lhs rhs : Expr) (caller : Name := .anonymous) (closedCaller := false) : MetaM Expr := do
  let proof ← inlineLink rhs (mkRawNatLit 0) caller closedCaller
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
        array, kept, array || lhs.isAppOf ``Prog.den || lhs.isAppOf ``Prog.out)
  let name := (← getCurrNamespace) ++ n.getId
  if !array || (kept && !tarn.scalarFrames.get (← getOptions)) then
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
    -- A contract can live in the Tarn namespace. Only skip definitions
    -- from library modules, so both sides abstract the same retained calls.
    _root_.guard (!cs.contains c && !ofLean env c)
    if let some idx := env.getModuleIdxFor? c then
      _root_.guard (env.header.moduleNames[idx.toNat]!.getRoot != `Tarn)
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
      usesOp env src (fun n => n.getPrefix == `Tarn.Core || [``loopExc, ``loopId, ``_root_.ite, ``Bind.bind, ``Except.bind].contains n) then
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
      let env ← getEnv
      let r := if cs.isEmpty then rhs else exposeHelpers env cs rhs
      let params := cs.map fun c => (c,fun _ => return (← getConstInfo c).type)
      withLocalDeclsD params fun xs => do
        let sub := fun (e : Expr) => e.replace fun t => do
          let c ← t.constName?
          xs[cs.idxOf c]?
        -- Precompile matches and binds around failures need the same
        -- conversion as kernel_rfl, after abstracting earlier frames.
        let src := sub r
        let pr ← if top then linkId (sub l) src caller (!f.isConstOf ``noAFns) else linkFrame (sub l) src caller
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

/-- Close a structurally assembled source equation with the same kernel
    check as a stateless link. No tactic search or reduction budget override. -/
def checkEquation (name : Name) (lhs rhs pr : Expr) : MetaM Unit := do
  let type ← mkEq lhs rhs
  if let some ex ← addWithin (.thmDecl {name, type, value := ShareCommon.shareCommon pr, levelParams := []}) then throw ex

end Tarn.Read
