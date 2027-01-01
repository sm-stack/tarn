import Tarn.Tx.Reader.Link

namespace Tarn.Read
open Lean Meta Elab Command Tx

/-- Keep long chains of actions and their literal lists out of the
    enclosing declaration. The named fragments are ordinary definitions,
    so the action proof still reduces the exact tree returned by the reader. -/
private def chunkArms (name : Name) (tree : Expr) : MetaM Expr := do
  let tree := ShareCommon.shareCommon' tree
  let size ← tree.numObjs
  if size < DAG.Obligation.armThreshold then return tree
  -- The compiler visits a shared operand at each use. Count both
  -- edges, while computing the weight of each subterm only once.
  let costs ← IO.mkRef ({} : Std.HashMap Expr Nat)
  let index ← IO.mkRef 0
  let result ← withAtLeastMaxRecDepth size <| Core.transform tree (post := fun e => do
    unless e.isApp do return .done e
    let seen ← costs.get
    let weight := e.getAppArgs.foldl (fun n x => n + seen.getD x 0) 1
    if weight ≥ DAG.Obligation.armChunk && !e.hasFVar && !e.hasLooseBVars && !e.hasMVar then
      if let some ctor := e.getAppFn.constName? then
        if let some (.ctorInfo info) := (← getEnv).find? ctor then
          if e.getAppNumArgs == info.numParams + info.numFields then
            let type ← inferType e
            let i ← index.get
            let part := name ++ `arms ++ Name.mkSimple s!"part{i}"
            let hints := ReducibilityHints.regular (getMaxHeight (← getEnv) e + 1)
            addAndCompile (.defnDecl {name := part, levelParams := [], type, value := e, hints, safety := .safe})
            index.set (i+1)
            return .done (mkConst part)
    costs.modify (·.insert e weight)
    return .done e)
  let root := name ++ `arms ++ `tree
  let value := ShareCommon.shareCommon' result
  let hints := ReducibilityHints.regular (getMaxHeight (← getEnv) value + 1)
  withAtLeastMaxRecDepth size <|
    addAndCompile (.defnDecl {name := root, levelParams := [], type := mkConst ``DAG.Arms, value, hints, safety := .safe})
  return mkConst root

/-- The arms of `f`. An error in the arm of a selector stands at its method. -/
elab "ordered_ap% " f:ident " [" doors:(num ident),* "]" : term => withCurrHeartbeats do
  let name ← realizeGlobalConstNoOverloadWithInfo f
  let fault ← IO.mkRef #[]
  -- A constructor also takes its image and its arguments. Neither may
  -- reach the graph except as the operand of a read of the code.
  forallTelescope (← getConstInfo name).type fun xs _ => do
    let whole := (readArms fault (mkAppN (mkConst name) xs)).run
      {imperative := true, action? := some txHead, path := #[name], procedures := wordBodies.getState (← getEnv)}
    let (tree, state) ← try whole catch e =>
        let doors := doors.getElems.map (·.raw)
        let door? (n : Nat) := doors.find? (·[0].isNatLit? == some n)
        let met ← fault.get
        let some at_ := if doors.size == 1 then doors[0]? else met.reverse.findSome? door? | throw e
        throwErrorAt at_[1] e.toMessageData
    if tree.hasAnyFVar (fun x => xs.contains (.fvar x)) then
      throwError "the constructor uses its bytes other than through codeArg and deploy"
    chunkArms name (← programArms state tree)

/-- A large source can outlive one elaborator process. Each checkpoint
    stores only the name of a checked equation from the original entry.
    Importing its RHS avoids replaying the preceding simplifier passes. -/
initialize sourceStages : SimplePersistentEnvExtension (Name × Name) (Array (Name × Name)) ←
  registerSimplePersistentEnvExtension { addEntryFn := Array.push, addImportedFn := Array.flatten }

private def sourceStage (env : Environment) (name : Name) : Option Name :=
  let stages := sourceStages.getState env
  [`cells,`accesses,`words,`scalars].find? fun pass => stages.contains (name,pass)

private def checkpoint (name pass : Name) := name ++ `checkpoint ++ pass

private def heldThreshold := 512

-- Store the helper and the number of arguments still needed at each
-- binder. De Bruijn indices count lambdas as well as lets. Resolving
-- the head once avoids substituting a large RHS at every occurrence.
private abbrev Aliases := PersistentArray (Option (Name × Nat))

private def helperHead (env : Environment) (opened : NameSet) (aliases : Aliases) :
    Expr → Option (Name × Nat)
  | .const n _ => do
    _root_.guard (opened.contains n)
    return (n,(← env.find? n).type.getNumHeadForalls)
  | .bvar i => if i < aliases.size then aliases.get! (aliases.size - 1 - i) else none
  | _ => none

private def helperAlias (env : Environment) (opened : NameSet) (aliases : Aliases)
    (rhs : Expr) : Option (Name × Nat) := do
  let (n,need) ← helperHead env opened aliases rhs.getAppFn'
  let given := rhs.getAppNumArgs'
  -- A saturated call belongs to the RHS itself, not to uses of its result.
  if given < need then some (n,need-given) else none

/-- Count static applications, including those reached through another
    opened definition. Two visits suffice, even for a diamond. A loop
    contributes its body once, independent of its trip count. -/
def repeatedHelpers (env : Environment) (root : Name) (opened : NameSet) : NameSet := Id.run do
  let mut once : NameSet := {}
  let mut twice : NameSet := {}
  let mut todo := [root]
  while let name :: rest := todo do
    todo := rest
    if twice.contains name then continue
    if once.contains name then twice := twice.insert name else once := once.insert name
    let some (.defnInfo info) := env.find? name | continue
    let mut terms := [(info.value,0,(PersistentArray.empty : Aliases))]
    while let (e,arity,aliases) :: tail := terms do
      terms := tail
      match e with
      | .app f x => terms := (f,arity+1,aliases) :: (x,0,aliases) :: terms
      | .letE _ _ x b _ =>
        let next := aliases.push (helperAlias env opened aliases x)
        terms := (x,0,aliases) :: (b,arity,next) :: terms
      | .lam _ _ b _ => terms := (b,0,aliases.push none) :: terms
      | .proj _ _ b => terms := (b,0,aliases) :: terms
      | .mdata _ b => terms := (b,arity,aliases) :: terms
      | .const .. | .bvar .. =>
        if let some (n,need) := helperHead env opened aliases e then
          if need ≤ arity then todo := n :: todo
      | _ => pure ()
  return twice

private def isTurn (x : Expr) : Bool :=
  x.isAppOfArity ``Link.loop 5 || x.isAppOfArity ``Link.filled 5

/-- Use the same lowered body as the source-stage cost model. Some
    handoffs require the caller's range facts and have no words equation. -/
def substantial (space : Name) : MetaM Bool := do
  let env ← getEnv
  let some f := env.find? (space ++ `words) <|> env.find? (space ++ `continuation) | return false
  let body := f.value!
  return (body.find? isTurn).isSome || (← body.numObjs) ≥ heldThreshold

private def largeSource (e : Expr) : MetaM Bool := do
  let env ← getEnv
  let size ← IO.mkRef (← (ShareCommon.shareCommon' e).numObjs)
  let loops := isTurn
  let count ← IO.mkRef 0
  -- A named procedure has one word proof, but the enclosing buffer
  -- still visits the turns at each call until its layout is fixed.
  let costs ← IO.mkRef ({} : NameMap (Nat × Nat))
  e.forEach fun t => do
    if loops t then count.modify (·+1)
    let some (.str n "continuation") := t.getAppFn.constName? | return
    let some f := env.find? (n ++ `words) | return
    unless f.type.getNumHeadForalls == t.getAppNumArgs do return
    let (weight,turns) ← if let some c := (← costs.get).find? n then pure c else do
      let turns ← IO.mkRef 0
      f.value!.forEach fun x => do if loops x then turns.modify (·+1)
      let c := (← f.value!.numObjs, ← turns.get)
      costs.modify (·.insert n c)
      pure c
    size.modify (·+weight)
    count.modify (·+turns)
  return (← count.get) ≥ DAG.Obligation.sourceLoops || (← size.get) ≥ DAG.Obligation.sourceThreshold

/-- Run a lifted source pass in the kernel before starting the next. -/
def stage (name : Name) (lifted : Bool) (label : Name) (lhs : Expr)
    (result : Simp.Result) : MetaM Simp.Result := do
  unless lifted && result.proof?.isSome do return result
  Meta.resetCache
  let thm ← unused (name ++ `specialized ++ label)
  withCurrHeartbeats <| Read.checkEquation thm (ShareCommon.shareCommon lhs) (ShareCommon.shareCommon result.expr) (← result.getProof)
  return {expr := result.expr, proof? := some (mkConst thm)}

/-- Resume from a checked equation, or run all passes for a small source. -/
def stagePasses (name : Name) (lifted : Bool) (paused : IO.Ref Bool)
    (control : MetaM Simp.Result) (cells : Simp.Result → MetaM Simp.Result)
    (finish : Simp.Result → MetaM Simp.Result) : MetaM Simp.Result := do
  let resume := sourceStage (← getEnv) name
  let stage := stage name lifted
  let save (pass : Name) (r : Simp.Result) : MetaM Simp.Result := do
    let thm := checkpoint name pass
    Meta.resetCache
    withCurrHeartbeats <| Read.checkEquation thm (mkConst name) (ShareCommon.shareCommon r.expr) (← r.getProof)
    modifyEnv fun env => sourceStages.addEntry env (name,pass)
    paused.set true
    return {expr := r.expr,proof? := some (mkConst thm)}
  let r ← if let some pass := resume then do
      let thm := checkpoint name pass
      let some (_,_,rhs) := (← getConstInfo thm).type.eq? | throwError "expected a source equation"
      pure ({expr := rhs, proof? := some (mkConst thm)} : Simp.Result)
    else control
  if resume == some `cells then return r
  if lifted && resume.isNone && (← largeSource r.expr) then
    return ← save `scalars r
  let arrays := lifted && (r.expr.find? fun x => x.isAppOf ``Array.replicate ||
      x.isAppOf ``Link.loop || x.isAppOf ``Link.filled ||
      (x.getAppFn.constName? matches some (.str _ "continuation"))).isSome
  let check (pass : Name) (p : Expr) : MetaM Expr := do
    unless lifted do return p
    let n ← unused (name ++ `specialized ++ pass)
    withCurrHeartbeats <| hoist n (← inferType p) p
  let r ← if !arrays || resume == some `words || resume == some `accesses then pure r else do
    r.mkEqTrans (← stage `words r.expr (← FromPure.wordLoops r.expr (check `loop)))
  if resume == some `scalars then return ← save `words r
  let r ← if !arrays || resume == some `accesses then pure r else do
    let memory ← stage `memory r.expr (← FromPure.memory r.expr (check `access))
    let passes ← stage `passes memory.expr (← FromPure.expandPasses memory.expr)
    r.mkEqTrans (← memory.mkEqTrans passes)
  if resume == some `words then return ← save `accesses r

  let r ← cells r
  if resume == some `accesses then return ← save `cells r
  finish r

def stagePaused (name : Name) (paused : IO.Ref Bool) : CommandElabM Bool := do
  unless ← paused.get do return false
  if sourceStage (← getEnv) name == some `scalars then
    DAG.Obligation.report "source" name DAG.Obligation.sourcePasses
  return true

/-- For a large staged source the list of nodes is kernel data. Compiling
    every cons into executable code in the same module as the source
    retains all of those compiler artifacts. The cache supplies proposals
    only. The graph proof and the source link refer to the declaration. -/
initialize proposals : SimplePersistentEnvExtension (Name × DAG.Entry) (Array (Name × DAG.Entry)) ←
  registerSimplePersistentEnvExtension { addEntryFn := Array.push, addImportedFn := Array.flatten }

def entryValue (read : Name) : MetaM DAG.Entry := do
  if let some (_,a) := (proposals.getState (← getEnv)).find? (·.1 == read) then return a
  unsafe evalExpr DAG.Entry (mkConst ``DAG.Entry) (mkConst read)

def addProposal (name : Name) (entry : DAG.Entry) : MetaM (Name → Expr → Expr → MetaM Unit) := do
  let staged := (sourceStage (← getEnv) name.getPrefix).isSome && entry.nodes.length > DAG.Obligation.stagedNodes
  if staged then modifyEnv fun env => proposals.addEntry env (name,entry)
  let add (name : Name) (type value : Expr) : MetaM Unit := do
    let value := ShareCommon.shareCommon' value
    let hints := .regular (getMaxHeight (← getEnv) value + 1)
    let decl := Declaration.defnDecl {name, levelParams := [], type, value, hints, safety := .safe}
    withAtLeastMaxRecDepth (← value.numObjs) do
      if staged then
        addDecl decl
        modifyEnv (addNoncomputable · name)
      else addAndCompile decl
  return add

-- Expose a child region without running through its writes. The final
-- link still compares the result with Grow.run in the kernel.
open DAG in
private def child (v : Kernel.Env → Nat → Nat) (cd : TxCall) (ex : Extra)
    (wide : Option Wide) (b : Grow) (f : Front) (out : Out) (p : Grow) (o k : Tail) : Tail :=
  fun e => b.run v cd ex (fun _ _ => .halts)
    (out.eval v cd ex (fun e => f.lead.bytes (v e) ++ contents e) fun d e2 =>
      p.run v cd {ex with ret := d} o k
        (refill e2 (if wide.isNone && f.across then e.arr else unders e2)))
    (refill e (if wide.isNone && f.across then e.arr else topped [] e.arr))

private def appendPiece (e : Kernel.Env) (bs : List Nat) : Kernel.Env :=
  DAG.lay e (DAG.contents e ++ bs)

/-- Cut a wide turn at the carried words and individual table writes.
    The two sides use different environment projections. Reducing an
    entire turn by reflexivity keeps all preceding writes and arithmetic
    reductions alive for every word. Split again at an arithmetic
    operator if a single word still has a large expression. -/
private partial def compareFrame (fresh : MetaM Name) (memo : IO.Ref (Std.HashMap (Expr × Expr) Expr))
    (lhs rhs : Expr) (depth := 0) : MetaM Expr := do
  if lhs == rhs then return ← mkEqRefl lhs
  if let some proof := (← memo.get)[(lhs,rhs)]? then return proof
  let save (proof : Expr) := do
    -- Keep a few arithmetic steps in one proof. Each checked boundary
    -- releases the kernel's reduction cache. The type annotation keeps
    -- congruence from rechecking the leaves against the entire turn.
    let expected ← mkEq lhs rhs
    let h ← if depth % 4 == 0 then hoist (← fresh) expected proof
      else pure (mkExpectedPropHint proof expected)
    memo.modify (·.insert (lhs,rhs) h)
    return h
  let type ← inferType lhs
  let list := toTypeExpr (List Nat)
  let width ← lhs.numObjs
  let other ← rhs.numObjs
  -- Large shared terms need only the outer operators separated. Small
  -- words with costly environment projections benefit from finer cuts.
  let scalar := type.isConstOf ``Nat && DAG.Obligation.splitScalar width other depth
  -- Stop arithmetic reduction at the operator. A carried word can
  -- itself be a large expression over several table projections.
  let ops := [``Nat.add, ``Nat.sub, ``Nat.mul, ``Nat.mod, ``Nat.div, ``Nat.land, ``Nat.lor, ``Nat.xor]
  let (a,b) ← if type == list || scalar then do
      let expose (t : Expr) := withCanUnfoldPred (fun _ c =>
        pure (!([ ``DAG.splice, ``Tarn.bytesOf, ``Tarn.bytesAt, ``DAG.cellOf, ``_root_.ite ] ++ ops).contains c.name)) (whnf t)
      pure (← expose lhs, ← expose rhs)
    else pure (lhs,rhs)
  let branch := scalar && a.isAppOfArity ``_root_.ite 5
  let f := a.getAppFn
  unless f == b.getAppFn && a.getAppNumArgs == b.getAppNumArgs &&
      (f.isFVar || f.isConstOf ``DAG.splice || f.isConstOf ``List.cons ||
       f.isConstOf ``Tarn.bytesOf || f.isConstOf ``DAG.cellOf || branch || (scalar && f.constName?.any ops.contains)) && a.isApp do
    return ← save (← mkEqRefl lhs)
  let skip := if branch then 3 else if f.isConstOf ``List.cons then 1 else 0
  let xs := a.getAppArgs
  let ys := b.getAppArgs
  let mut proof ← mkEqRefl (mkAppN f xs[:skip])
  for i in [skip:xs.size] do
    proof ← mkCongr proof (← compareFrame fresh memo xs[i]! ys[i]! (if scalar then depth+1 else depth))
  save proof

/-- Paths through the two operands of each iterator or branch identify
    the equations independently of which ones an earlier module finished.
    Reopen the telescope against this visit's variables. The parent proof
    is still checked with the actual arguments and conclusion. -/
private structure TurnSlice where
  base : Name
  used : IO.Ref Nat
  limit : Nat

private def TurnSlice.reuse (name : Name) (lhs rhs : Expr) : MetaM Expr := do
  let c ← Closure.mkValueTypeClosure (← mkEq lhs rhs) (← mkEqRefl lhs) (zetaDelta := false)
  unless c.type == (← getConstInfo name).type do
    throwError "the imported turn {name} does not match this entry"
  return mkAppN (mkConst name c.levelArgs.toList) c.exprArgs

-- Equality of the test suffices regardless of how it was decided.
private theorem sameTest (α : Type) (p q : Prop) (d : Decidable p) (e : Decidable q)
    (h : p = q) : @_root_.ite α p d = @_root_.ite α q e := by
  subst q
  rw [Subsingleton.elim d e]

/-- Compare the two runs down to one turn at a time. Reducing a concrete
    trip count while looking for a common head can execute the entire
    prefix of a table computation. Keep each iterator abstract until both
    sides agree on the turn and the continuation. -/
private partial def compareTurns (slice : TurnSlice) (path : Nat) (lhs rhs : Expr) : MetaM Expr := do
  let name := slice.base.appendIndexAfter path
  if (← getEnv).contains name then return ← TurnSlice.reuse name lhs rhs
  let index ← IO.mkRef 0
  let fresh : MetaM Name := do
    let i := (← index.get) + 1
    index.set i
    return (name ++ `frame).appendIndexAfter i
  -- Keep the preceding environment shared across consecutive writes.
  -- Reducing the recursor with the entire environment and continuations
  -- in scope can copy all the earlier splices at each step.
  let rec view (t : Expr) : MetaM Expr := do
    let t ← withCanUnfoldPred (fun _ c =>
      pure (![ ``DAG.iterate, ``DAG.grow, ``_root_.ite, ``DAG.Grow.run, ``DAG.Flow.eval ].contains c.name)) (whnf t)
    -- Reduce a control step with a fresh environment first. A hash of
    -- many reads otherwise duplicates the entire preceding memory state.
    if t.isAppOfArity ``DAG.Flow.eval 7 then
      let #[v,cd,ex,p,k,e,s] := t.getAppArgs | return t
      -- An early exit applies the continuation to an updated frame.
      -- Stop again at Flow.eval before unfolding that continuation:
      -- its first step may already be the next loop.
      if p.isAppOfArity ``DAG.Flow.next 2 then
        let nat := mkConst ``Nat
        let values := mkApp4 (mkConst ``List.map [0,0]) nat nat (mkApp v e).headBeta p.appArg!
        let frame := mkApp3 (mkConst ``DAG.assign) e p.appFn!.appArg! values
        return ← view (mkApp2 k frame s)
      return ← withLocalDeclD `env (mkConst ``Kernel.Env) fun z => do
        let u ← withCanUnfoldPred (fun _ c =>
          pure (![ ``DAG.iterate, ``DAG.grow, ``_root_.ite, ``DAG.Grow.run ].contains c.name))
          (whnf (mkAppN (mkConst ``DAG.Flow.eval) #[v,cd,ex,p,k,z,s]))
        let u ← if u.isAppOf ``DAG.Grow.run then view u else pure u
        return u.replaceFVar z e
    unless t.isAppOfArity ``DAG.Grow.run 8 do return t
    let #[v,cd,ex,p,out,k,e,s] := t.getAppArgs | return t
    let go (p e : Expr) := mkAppN (mkConst ``DAG.Grow.run) #[v,cd,ex,p,out,k,e,s]
    let word (x : Expr) := (mkApp2 v e x).headBeta
    let arr := mkApp (mkConst ``Kernel.Env.arr) e
    let xs := p.getAppArgs
    match p.getAppFn.constName? with
    | some ``DAG.Grow.built =>
      let entry := mkAppN (mkConst ``child) #[v,cd,ex,xs[2]!,xs[3]!,xs[4]!,xs[5]!,xs[6]!,out,k,e,s]
      let some u ← delta? entry | return t
      view u.headBeta
    | some ``DAG.Grow.done => withLocalDeclD `env (mkConst ``Kernel.Env) fun z => do
      let next := (mkApp2 k z s).headBeta
      let result ← view next
      return result.replaceFVar z e
    | some ``DAG.Grow.part | some ``DAG.Grow.put =>
      let (n,x) := if p.isAppOf ``DAG.Grow.part then (xs[0]!,xs[1]!) else (mkRawNatLit 32,xs[0]!)
      let bytes := mkApp2 (mkConst ``Tarn.bytesOf) n (word x)
      view (go xs.back! (mkApp2 (mkConst ``appendPiece) e bytes))
    | some ``DAG.Grow.raw =>
      let bytes := mkApp3 (mkConst ``Tarn.bytesAt) (mkApp (mkConst ``Tarn.Call.data) (mkApp (mkConst ``TxCall.toCall) cd)) (word xs[0]!) (word xs[1]!)
      view (go xs.back! (mkApp2 (mkConst ``appendPiece) e bytes))
    | some ``DAG.Grow.poke =>
      let at_ := mkApp2 (mkConst ``Nat.mul) (mkRawNatLit 32) (word xs[1]!)
      let bytes := mkApp2 (mkConst ``Tarn.bytesOf) (mkRawNatLit 32) (word xs[4]!)
      let bs := mkApp3 (mkConst ``DAG.splice) (mkApp arr xs[0]!) at_ bytes
      let all := mkApp3 (mkConst ``DAG.setRegion) arr xs[0]! bs
      view (go xs.back! (mkApp2 (mkConst ``DAG.refill) e all))
    | some ``DAG.Grow.peek =>
      let x := mkApp2 (mkConst ``DAG.cellOf) (mkApp arr xs[0]!) (word xs[1]!)
      view (go xs.back! (mkApp3 (mkConst ``DAG.bindWord) e xs[4]! x))
    | some ``DAG.Grow.read =>
      let x := mkAppN (mkConst ``DAG.Read.get) #[cd,s,ex,(mkApp v e).headBeta,xs[0]!]
      view (go xs.back! (mkApp3 (mkConst ``DAG.bindWord) e xs[1]! x))
    | _ => withLocalDeclD `env (mkConst ``Kernel.Env) fun z =>
        withLocalDeclD `leave (mkConst ``DAG.Tail) fun o =>
        withLocalDeclD `next (mkConst ``DAG.Tail) fun r => do
        let u ← withCanUnfoldPred (fun _ c =>
          pure (![ ``DAG.iterate, ``DAG.grow, ``_root_.ite ].contains c.name))
          (whnf (mkAppN (mkConst ``DAG.Grow.run) #[v,cd,ex,p,o,r,z,s]))
        let t := u.replaceFVars #[o,r,z] #[out,k,e]
        if u.getAppFn == o || u.getAppFn == r then return ← view t.headBeta
        return t
  let prove (h : Expr) := do
    let checked ← hoist name (← mkEq lhs rhs) h
    if slice.limit != 0 && path != 1 then
      let cost := DAG.Obligation.turnWeight (← index.get) (← h.numObjs)
      slice.used.modify (· + cost)
      if (← slice.used.get) ≥ slice.limit then
        throw (.error .missing (.tagged `tarn.turns "more loop equations"))
    return checked
  -- Scalar loops and branches inside a table turn need the same
  -- treatment even if this particular continuation opens no table.
  let wide := (← lhs.numObjs) ≥ DAG.Obligation.wideTurn
  unless wide || (lhs.find? fun t => t.isAppOf ``DAG.grow || t.isAppOf ``DAG.iterate ||
      t.isAppOf ``_root_.ite).isSome do return ← prove (← mkEqRefl lhs)
  let a ← view lhs
  let b := ShareCommon.shareCommon' (← view rhs)
  if wide && a.getAppFn.isFVar && a.getAppFn == b.getAppFn then
    return ← prove (← compareFrame fresh (← IO.mkRef {}) a b)
  let loop := a.isAppOf ``DAG.grow || a.isAppOf ``DAG.iterate
  unless (loop || a.isAppOfArity ``_root_.ite 5) && a.getAppFn == b.getAppFn && a.getAppNumArgs == b.getAppNumArgs do
    return ← prove (← mkEqRefl lhs)
  let xs := a.getAppArgs
  let ys := b.getAppArgs
  let offset := if loop then 0 else 3
  -- Visit both subtrees before emitting any declarations for their
  -- parent. A batch may finish at either child and revisit the parent.
  let mut children := #[]
  for j in [offset:offset+2] do
    let x := xs[j]!
    let y := ys[j]!
    let n := if loop then (if a.isAppOf ``DAG.grow then 6 else 4) - 2 * j else 0
    let g ← forallBoundedTelescope (← inferType x) n fun args _ => do
      let mut g ← compareTurns slice (2*path + (j-offset)) (x.beta args) (y.beta args)
      -- Supply both functions explicitly. Inferring them by unification
      -- reduces the very iterators that this comparison keeps abstract.
      for i in (List.range args.size).reverse do
        let v := args[i]!
        let l := x.beta args[:i]
        let r := y.beta args[:i]
        let t ← inferType v
        let family := mkLambda `_ .default t (← inferType (mkApp l v))
        g := mkApp5 (mkConst ``funext [1,1]) t family l r (← mkLambdaFVars #[v] g)
      return g
    children := children.push g
  -- A test can refer to an earlier table read. Comparing it as
  -- part of the parent would retain its entire arithmetic reduction
  -- alongside the proofs of both continuations.
  let mut h ← if !loop && xs[1]!.isAppOfArity ``Eq 3 && ys[1]!.isAppOfArity ``Eq 3 &&
      (xs[1]!.getArg! 0).isConstOf ``Nat && (ys[1]!.getArg! 0).isConstOf ``Nat then do
    let p := xs[1]!
    let q := ys[1]!
    let memo ← IO.mkRef {}
    let mut eq ← mkEqRefl (mkApp p.getAppFn (mkConst ``Nat))
    for i in [1:3] do
      eq ← mkCongr eq (← compareFrame fresh memo (p.getArg! i) (q.getArg! i))
    pure (mkApp6 (mkConst ``sameTest) xs[0]! p q xs[2]! ys[2]! eq)
  else mkEqRefl (mkAppN a.getAppFn xs[:offset])
  for g in children do h ← mkCongr h g
  for z in xs[offset+2:] do h ← mkCongrFun h z
  prove h

/-- An imported action equation is applied to the same arguments as
    the local proof. Only the turn comparison can span several modules. -/
private def stageProof (link : Name) (bodyOnly : Bool) (lhs cd pre : Expr) (run : Option Expr)
    (args : Array Expr) (action : MetaM Expr) : MetaM Expr := do
  let body := link ++ `actions
  let staged := (← getEnv).contains body && !bodyOnly
  let h ← if staged then pure (mkAppN (mkConst body) args) else action
  if bodyOnly then return ← mkLambdaFVars args h
  let h ← if let some target := run then do
      let mid := (← inferType h).appArg!
      if (mid.find? (·.isAppOf ``DAG.grow)).isSome then
        let h ← if staged then pure h else hoist (← unused (link ++ `body)) (← inferType h) h
        let slice : TurnSlice := { base := link ++ `turn, used := ← IO.mkRef 0,
                                   limit := (← getOptions).get `tarn.turnLimit 0 }
        pure (eqTrans (mkApp2 lhs cd pre) mid target h (← compareTurns slice 1 mid target))
      else pure h
    else pure h
  mkLambdaFVars args h

/-- For a large lifted entry, check the equation in the importing module.
    The graph is already available to the exporter. The bytecode proof
    still has to use the checked equation for the original declaration. -/
initialize pendingLinks : SimplePersistentEnvExtension Name (Array Name) ←
  registerSimplePersistentEnvExtension { addEntryFn := Array.push, addImportedFn := Array.flatten }

/-- All source suspension decisions are made here. Normal entries pass
    through normalization, reification and linking in the same module. -/
def stageEntry (name : Name) (canDefer : Bool) (normalize : CommandElabM Name)
    (reify : Name → CommandElabM (Option Nat)) (finish : Name → CommandElabM Unit) : CommandElabM Unit := do
  let staged := (sourceStage (← getEnv) name).isSome
  let lowered := staged && (← getEnv).contains (name ++ `specialized)
  let source ← if lowered then pure (name ++ `specialized) else normalize
  -- Check the final specialization and the reified arms in separate
  -- processes. Reification starts with the checked specialized constant.
  if !lowered && (sourceStage (← getEnv) name).isSome then return
  let some size ← reify source | return
  if canDefer && (staged || size > DAG.Obligation.stagedNodes) then
    if !staged then DAG.Obligation.report "source" name 0
    modifyEnv fun env => pendingLinks.addEntry env name
    return
  finish source

def pending (name : Name) (env : Environment) := (pendingLinks.getState env).contains name

/-- On large entries, serialize the source action proof before checking
    its loop equations against the trie. The importing module applies
    the theorem to the same four arguments as the unsplit proof. -/
def actionProof (name source link : Name) (doors : Array Door)
    (words : Option Expr) (image : Option Name) (whole bodyOnly : Bool)
    (addGraph : Name → MetaM (Expr × Expr × Lists)) : MetaM (Option (Expr × Expr × Expr)) := do
  let lhs := mkConst source
  let read := mkConst (name ++ `read)
  let nil := toExpr ([] : List Nat)
  Meta.resetCache
  let body := link ++ `actions
  let staged := (← getEnv).contains body && !bodyOnly
  let (graph,ok,lists) ← if staged then
      pure (mkConst (name ++ `read.graph),mkConst (name ++ `read.valid),none)
    else do
      let (graph,ok,lists) ← addGraph (name ++ `read)
      pure (graph,ok,some lists)
  let proof ← withLocalDeclD `cd (mkConst ``TxCall) fun cd => do
    withLocalDeclD `hash (← mkArrow (toTypeExpr (List Nat)) (mkConst ``Nat)) fun hash =>
    withLocalDeclD `eq (mkApp2 (mkConst ``DAG.Represents) cd hash) fun eq =>
    withLocalDeclD `pre (mkConst ``Own) fun pre => do
      let data := mkApp3 (mkConst ``Extra.mk) nil ((image.map mkConst).getD nil)
        ((words.map fun n => mkApp2 (mkConst ``ownData) n cd).getD nil)
      let run := (← delta? (mkAppN (mkConst ``DAG.sourceRun) #[read,graph,cd,hash,pre,data])).map (·.headBeta)
      Meta.resetCache
      let args := #[cd,hash,eq,pre]
      stageProof link bodyOnly lhs cd pre run args do
        let some l := lists | throwError "missing action proof"
        linkAction cd hash eq l pre lhs (run.map ({run := ·, part := link, doors, whole}))
  if bodyOnly then
    discard <| hoist body (← inferType proof) proof
    return none
  return some (graph,ok,proof)

/-- Operations on a staged entry. Entry supplies the ordinary reader
    and linker so these continuations can be removed as a unit. -/
structure Continuations where
  read : Syntax → CommandElabM Unit
  actions : Name → Name → Name → Array Door → Bool → MetaM Unit
  finish : Name → Name → Name → Array Door → CommandElabM Unit

namespace Continuations

def finishLink (self : Continuations) (name : Name) : CommandElabM Unit := do
  let env ← getEnv
  if (pendingLinks.getState env).contains name && !env.contains (name ++ `stdCore) then
    self.finish name (name ++ `specialized) (name ++ `link) #[]

def checkActions (self : Continuations) (f : Syntax) : CommandElabM Unit := withRoom (serial := true) do
  let name ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo f
  let env ← getEnv
  if (pendingLinks.getState env).contains name && !env.contains (name ++ `link.actions) then
    liftTermElabM <| withCurrHeartbeats <|
      self.actions name (name ++ `specialized) (name ++ `link) #[] true

def resumeEntry (self : Continuations) (f : Syntax) : CommandElabM Unit := withRoom (serial := true) do
  let name ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo f
  let env ← getEnv
  if (sourceStage env name).isSome && !env.contains (name ++ `read) then
    self.read f

def stageTurns (self : Continuations) (f : Syntax) : CommandElabM Unit := withRoom (serial := true) do
  let name ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo f
  withScope (fun s => {s with opts := s.opts.set `tarn.turnLimit DAG.Obligation.turnBin}) do
    try
      self.finishLink name
      DAG.Obligation.report "turns" name 0
    catch
      | .error at_ m =>
        unless m.hasTag (· == `tarn.turns) do throw (.error at_ m)
        DAG.Obligation.report "turns" name 1
      | e => throw e

end Continuations

end Tarn.Read
