/-
Symbolic evaluation of source terms. The mutually recursive readers share
one state and one slot numbering discipline.
-/
import Adder.Surface.Read.Base

namespace Adder.Read

open Lean Meta Elab Term Command

/-- A pure turn has no error alternative. -/
def turnResult (v : Expr) : Expr :=
  if v.isAppOf ``Except.ok && (v.appArg!.isAppOf ``Core.LoopStep.cont || v.appArg!.isAppOf ``Core.LoopStep.brk) then
    let st := v.appArg!
    let ctor := if st.isAppOf ``Core.LoopStep.cont then ``ForInStep.yield else ``ForInStep.done
    mkApp3 v.getAppFn (v.getArg! 0) (mkApp (mkConst ``ForInStep [0]) (st.getArg! 0))
      (mkApp2 (mkConst ctor [0]) (st.getArg! 0) st.appArg!)
  else if v.isAppOf ``ForInStep.done || v.isAppOf ``ForInStep.yield || v.isAppOf ``stepOf then
    mkApp3 (mkConst ``Except.ok [0,0]) (mkApp (mkConst ``List [0]) (mkConst ``Nat))
      (mkApp (mkConst ``ForInStep [0]) (v.getArg! 0)) v
  else v

theorem chooseFlag (flag a b : Nat) :
    (if flag ≠ 0 then a else b) = choose flag a b := by
  by_cases h : flag = 0 <;> simp [choose, h]

theorem choosePair (flag : Nat) (cd : Call) (a b : Nat) :
    (if flag ≠ 0 then keccak cd [a,b] else keccak cd [b,a]) =
      keccak cd [choose flag a b, choose flag b a] := by
  by_cases h : flag = 0 <;> simp [choose, h]

-- Prelude comparisons already produce a word flag. In the swapped-pair
-- idiom share both the flag and the hash. Keep other hashes in their arms.
def wordChoice? (e : Expr) : Option Expr := do
  _root_.guard (e.isAppOfArity ``_root_.ite 5 && (e.getArg! 0).isConstOf ``Nat)
  let p := (e.getArg! 1).consumeMData
  _root_.guard (p.isAppOfArity ``Ne 3 && (p.getArg! 0).isConstOf ``Nat && p.appArg!.nat? == some 0)
  let flag := p.getArg! 1
  let x := (e.getArg! 3).consumeMData
  let y := e.appArg!.consumeMData
  if x.isAppOfArity ``keccak 2 && y.isAppOfArity ``keccak 2 && x.getArg! 0 == y.getArg! 0 then
    if let some (_, [a,b]) := x.appArg!.listLit? then
      if let some (_, [c,d]) := y.appArg!.listLit? then
        if a == d && b == c then
          return mkApp4 (mkConst ``choosePair) flag (x.getArg! 0) a b
  return mkApp3 (mkConst ``chooseFlag) flag x y

register_option adder.closedFrames : Bool := {
  defValue := false
  descr := "Order closed array frames first for satellites and check each source equation separately"
}

register_option adder.projectArrays : Bool := {
  defValue := false
  descr := "Expose a word-only satellite cut for independent reads and length-preserving stores"
}

/-- Factor a straight-line transform into a gather, a closed word frame
    and a scatter. All reads must access the incoming versions and their
    indices must depend only on parameters. Keeping the actual updates in
    the caller preserves out-of-range and alias semantics. The resulting
    pair of Ap bodies is checked against the original helper by the same
    source equation as an unfactored frame. -/
private def projectArrays (f : Nat) (pk : Array Bool) (items : Array Item) (outs : Array Expr) :
    MetaM (Option (Array Bool × Array Bool × Expr × Expr)) := do
  if (pk.filter id).size < 2 then return none
  let word (j : Nat) := mkApp (mkConst ``E.var) (mkRawNatLit j)
  let mut reads := #[]
  let mut inputs := (Array.range pk.size).filter (!pk[·]!)
  let mut words := #[]
  let mut stores := #[]
  let mut data := #[]
  for h : i in [:items.size] do
    let d := pk.size+i
    match items[i] with
    | .wop op =>
      unless op.isAppOf ``WOp.aget || op.isAppOf ``WOp.alen do return none
      if (op.find? fun x => (var? x).any (· ≥ pk.size) || (varNo? x).any (· ≥ pk.size)).isSome then
        return none
      reads := reads.push (d,op)
      inputs := inputs.push d
    | .bind e => words := words.push (d,e)
    | .aop op =>
      unless op.isAppOf ``AOp.aset do return none
      let some a := varNo? (op.getArg! 0) | return none
      stores := stores.push (d,a,op.getArg! 1,op.appArg!)
      data := data ++ #[op.getArg! 1,op.appArg!]
    | _ => return none
  for v in outs do
    if v.isAppOf ``Val.w then data := data.push v.appArg!
  let payload := data.toList.eraseDups.toArray
  if payload.isEmpty || payload.size > 16 || inputs.isEmpty || inputs.size > 15 then return none
  let order := inputs ++ words.map Prod.fst
  let remap := renumberFrame (order.idxOf ·)
  let remote ← assembleAp (words.map fun (_,e) => .bind (remap e)) inputs.size
    (← apRet (payload.map fun e => valW (remap e)))
  let mut before : Array Item := reads.map fun (_,op) => .wop op
  let atCall := pk.size + reads.size
  let results := Array.replicate payload.size false
  let args := inputs.map fun k => valW (word (if k < pk.size then k else pk.size + (reads.map Prod.fst).idxOf k))
  before := before.push (.acall f args results atCall)
  let result (e : Expr) := word (atCall + payload.idxOf e)
  let dst (k : Nat) := varNo (if k < pk.size then k else atCall + payload.size + (stores.map Prod.fst).idxOf k)
  for (_,a,i,v) in stores do
    before := before.push (.aop (mkApp3 (mkConst ``AOp.aset) (dst a) (result i) (result v)))
  let returns ← outs.mapM fun v => do
    if v.isAppOf ``Val.w then return valW (result v.appArg!)
    return valA (dst (varNo? v.appArg!).get!)
  let wrapper ← assembleAp before pk.size (← apRet returns)
  return some (Array.replicate inputs.size false, results, remote, wrapper)

private def precompileFailure :=
  "precompile failure (none) must revert with throw []. EIP-150 forwards at most 63/64 " ++
  "of available gas, so a caller can force subcall OOG. To accept this risk, match Precompiles.tryWord explicitly."

-- A wrapper has already turned status zero into a May error. Catching it
-- would discard that guard. Report it here before the proof link fails.
private def checkPrecompileCatch (action : Expr) : ReadM Unit := do
  if usesOp (← getEnv) action isPrecompileCall then
    refuse action precompileFailure

mutual

/-- What `e` is, once nothing more can be done at its head: a term that is
    known, a number not known, an operation of `Plain.lean`, a constructor
    with what it holds, or a function. `env` is what the variables bound
    around `e` are, the innermost last. Bindings and requirements met on the
    way join the body. -/
partial def head (env : Array Expr) (e : Expr) : ReadM Expr := do
  match e with
  | .mdata _ b => head env b
  | .bvar i =>
    let some v := env[env.size - 1 - i]? | refuse e "a variable is not bound"
    if v.isMVar then head #[] v else return v
  | .letE _ type value body _ =>
    let x ← bind env (type.instantiateRev env) value
    called x e.letName!.eraseMacroScopes
    head (env.push x) body
  | .lam .. | .forallE .. | .sort .. | .lit .. => return e.instantiateRev env
  | .proj _ i s =>
    let (info, v) ← constructed (← head env s)
    head #[] v.getAppArgs[info.numParams + i]!
  | .fvar .. => refuse e
  | .mvar .. | .const .. | .app .. =>
    let fn := e.getAppFn
    let args := e.getAppArgs
    match fn with
    | .letE .. =>
      -- Keep the Call on a let-bound View so its Core action is saturated.
      if args.size == 1 && (← get).call == some (args[0]!.instantiateRev env) then
        return ← head #[] (applyCall (fn.instantiateRev env) (args[0]!.instantiateRev env))
      enter env fn env args 0
    | .lam .. => enter env fn env args 0
    | .const name us =>
      if [``ForIn.forIn, ``loopExc, ``loopId].contains name then
        throwError "legacy do-loop/ForIn is unsupported, use adder_do"
      if name.getPrefix == `Adder.Core then
        return ← readCore name (args.map (·.instantiateRev env))
      -- A Bool returned by a Core branch is already a word slot. The
      -- ABI encoder projects it with Bool.toNat after joining the arms.
      if name == ``Bool.toNat && args.size == 1 && (← get).arr then
        let flag := args[0]!.instantiateRev env
        if flag.isMVar && (← get).atoms.contains flag.mvarId! then return flag
      if name == ``tagged || name == ``stepOf || isOperation name then return e.instantiateRev env
      if isPrecompileCall name || name == ``precompileBytes ||
          (name == ``Option.getD && args.size == 3 &&
            args[1]!.getAppFn.constName?.any isPrecompileCall) then
        refuse e ("match the precompile directly. " ++ precompileFailure)
      if (name == ``MonadExcept.tryCatch || name == ``MonadExceptOf.tryCatch) && args.size ≥ 6 then
        checkPrecompileCatch (args[4]!.instantiateRev env)
      if (name == ``Except.tryCatch || name == ``Except.toOption) && args.size ≥ 3 then
        checkPrecompileCatch (args[2]!.instantiateRev env)
      -- What a function that keeps arrays does with one: `nat` and `arrv` read it.
      if (← get).arr && isArrayOp name then return e.instantiateRev env
      -- Nat's own arithmetic on what is not known: `nat` makes it a binding.
      if (name == ``Nat.pow || (name == ``HPow.hPow && args.size == 6 && args[0]!.isConstOf ``Nat)) &&
          !known (e.instantiateRev env) then
        throwError "the reader cannot compile Nat.pow on runtime values. Use wexp for wrapping exponentiation"
      if (naturalOp e).isSome && !known (e.instantiateRev env) then return e.instantiateRev env
      -- A loop, unless the number of turns is known: then it is written out.
      if name == ``iterate && args.size == 4 && !known (args[1]!.instantiateRev env) then return ← loop env args
      -- The turns left in a Core turn: no more than the count.
      if name == ``Min.min && args.size == 4 && ((← get).counts.isSome || (← get).arr) then return e.instantiateRev env
      if name == ``Outcome.require && args.size == 3 then
        let (cond, _) ← nat env args[0]!
        let bytes := args[1]!.instantiateRev env
        unless known bytes do refuse bytes "the bytes of a revert are fixed"
        let data ←
          try closed (List Nat) bytes
          catch _ => refuse bytes
        if (← get).side then
          return mkApp3 (mkConst ``Prog.req) cond (← mkListLit (mkConst ``Nat) (data.map mkRawNatLit))
            (← side env args[2]!)
        modify fun s => { s with items := s.items.push (.req cond data) }
        return ← head env args[2]!
      -- A choice between outcomes by what is not known: one by what is
      -- known is Lean's to take, below, whatever it is written with.
      if name == ``_root_.ite && args.size == 6 && args[0]!.isAppOf ``Surface.View then
        let cd := args[5]!
        let ty := mkApp (mkConst ``May [0]) args[0]!.appArg!
        return ← head env (mkApp5 fn ty args[1]! args[2]! (mkApp args[3]! cd) (mkApp args[4]! cd))
      if name == ``_root_.ite && args.size == 5 && known (args[1]!.instantiateRev env) && !known (e.instantiateRev env) then
        -- Unfolding ite as an ordinary function would bind both arms,
        -- including loops that the constant test discards.
        let dec := mkApp2 (mkConst ``Decidable.decide) (args[1]!.instantiateRev env) (args[2]!.instantiateRev env)
        let yes ← closed Bool dec
        return ← head env (if yes then args[3]! else args[4]!)
      if name == ``Array.map && args.size == 4 && uintLimb args[0]! &&
          args[2]!.eta.isAppOf ``Word256.val && (← get).arr then
        return ← arrv env args[3]!
      if name == ``_root_.ite && args.size == 5 && !known (args[1]!.instantiateRev env) then
        let type ← headForm (args[0]!.instantiateRev env)
        if type.isConstOf ``Outcome then return ← choice env args
        if type.isAppOf ``Except then return ← mayIf env args
        if type.isAppOf ``ForInStep then return (← mayIf env args).appArg!
        if (← get).arr && isArr type then
          let err := mkApp (mkConst ``List [0]) (mkConst ``Nat)
          let ok := mkApp2 (mkConst ``Except.ok [0,0]) err type
          let ty := mkApp2 (mkConst ``Except [0,0]) err type
          return (← mayIf env #[ty,args[1]!,args[2]!,mkApp ok args[3]!,mkApp ok args[4]!]).appArg!
        -- Keep comparisons intact before Nat.decLt unfolds to a successor.
        if type.isConstOf ``Nat then
          if let some proof := wordChoice? (e.instantiateRev env) then
            let flag := proof.getArg! 0
            if proof.isAppOf ``choosePair then
              let select := mkApp (mkConst ``choose) (← bind #[] (mkConst ``Nat) flag)
              let (a,b) := (proof.getArg! 2, proof.appArg!)
              let pair ← mkListLit (mkConst ``Nat) [mkApp2 select a b, mkApp2 select b a]
              return mkApp2 (mkConst ``keccak) (proof.getArg! 1) pair
            return mkApp3 (mkConst ``choose) flag (proof.getArg! 1) proof.appArg!
          if let some (a, b) ← natEq? (args[1]!.instantiateRev env) then
            let c := mkApp2 (mkConst ``weq) a b
            -- `chooseEq` turns the source's side into this choice where the
            -- test is decided by Nat's instance on the two numbers as they
            -- stand. A typed word's `.val` leaves an instance that only
            -- unfolds to it: the source then stays as written, and the flag
            -- of an equality is `weq` by unfolding, which a choice of 1 and
            -- 0 by `weq` is not, for the kernel.
            let p := args[1]!.instantiateRev env
            let inst := args[2]!.instantiateRev env
            let rewritten := (inst.isAppOfArity ``instDecidableEqNat 2 || inst.isAppOfArity ``Nat.decEq 2) &&
              inst.appFn!.appArg! == a && inst.appArg! == b
            if !rewritten && p.isAppOfArity ``Eq 3 && (p.getArg! 0).isConstOf ``Nat &&
                (args[3]!.instantiateRev env).nat? == some 1 && (args[4]!.instantiateRev env).nat? == some 0 then
              return c
            return mkApp3 (mkConst ``choose) c (args[3]!.instantiateRev env) (args[4]!.instantiateRev env)
          let p := args[1]!.instantiateRev env
          if p.isAppOfArity ``Eq 3 && (p.getArg! 0).isConstOf ``Bool &&
              p.appArg!.isConstOf ``Bool.true && (p.getArg! 1).isMVar then
            return mkApp3 (mkConst ``choose) (p.getArg! 1) (args[3]!.instantiateRev env) (args[4]!.instantiateRev env)
          if p.isAppOfArity ``Ne 3 && (← headForm (p.getArg! 0)).isConstOf ``Nat then
            let c := mkApp2 (mkConst ``weq) (p.getArg! 1) p.appArg!
            return mkApp3 (mkConst ``choose) c (args[4]!.instantiateRev env) (args[3]!.instantiateRev env)
          if [``LT.lt, ``LE.le, ``GT.gt, ``GE.ge].contains (p.getAppFn.constName?.getD .anonymous) && p.getAppNumArgs == 4 &&
              (← headForm (p.getArg! 0)).isConstOf ``Nat then
            let (x,y) := (p.getArg! 2, p.getArg! 3)
            let rev := p.isAppOf ``GT.gt || p.isAppOf ``LE.le
            let c := mkApp2 (mkConst ``wlt) (if rev then y else x) (if rev then x else y)
            let (a,b) := (args[3]!.instantiateRev env, args[4]!.instantiateRev env)
            let neg := p.isAppOf ``LE.le || p.isAppOf ``GE.ge
            return mkApp3 (mkConst ``choose) c (if neg then b else a) (if neg then a else b)
      if (← getEnv).find? name matches some (.ctorInfo _) then return e.instantiateRev env
      if let some info ← getMatcherInfo? name then return ← arm env name us info args
      if known e then return e
      let args := args.map (·.instantiateRev env)
      if args.all (!·.hasExprMVar) then return mkAppN fn args
      -- A function kept as one, of a function that keeps arrays: a call.
      let localEnv ← getEnv
      let st ← get
      -- The array schedule guards an entire throwing call, including nested calls.
      let shared := plainFn.hasTag localEnv name && !inlineHelper localEnv name &&
        !expandAt (← getOptions) name (some st.level) st.caller &&
        !(!st.arr && (localEnv.find? name).any fun info =>
          (info.value?).any (raises localEnv ·))
      inCall name do
        if (← get).arr && shared then
          if let some v ← acall name us args then return v
        -- A function kept as one: a call, unless every function is written out.
        if !(← get).placed && !(← get).place.contains name && shared then
          if let some v ← call name us args then return v
        match ← getConstInfo name with
        | .defnInfo info =>
          if hasSmartUnfoldingDecl (← getEnv) name then
            -- A recursive function: Lean unfolds it one step, on arguments
            -- named first so that nothing is computed twice.
            let app := mkAppN fn (← bindAll (← inferType fn) args)
            let some next ← unfoldDefinition? app | refuse app "it recurses on what is not known"
            head #[] next
          else enter #[] (info.value.instantiateLevelParams info.levelParams us) #[] args 0
        | .recInfo _ =>
          let app := mkAppN fn args
          let next ← limited .default (whnfCore app)
          if next == app then refuse app "it takes apart what is not known"
          head #[] next
        | _ => refuse (mkAppN fn args)
    | .mvar m =>
      if let some (kept, term) := (← get).later[m]? then
        if ← stopsAt m then return ← stopped env fn args
        return ← enter kept term env args 0
      if args.isEmpty then return e else refuse (mkAppN fn (args.map (·.instantiateRev env)))
    | _ =>
      -- The function is itself to be worked out: a variable, a projection.
      let f ← if let .bvar i := fn then pure (env[env.size - 1 - i]?.getD fn) else head env fn
      if args.isEmpty then return f
      if let .mvar m := f then
        if let some (kept, term) := (← get).later[m]? then
          if ← stopsAt m then return ← stopped env f args
          return ← enter kept term env args 0
      unless f.isLambda || f.getAppFn.isConst do refuse (mkAppN f (args.map (·.instantiateRev env)))
      head #[] (mkAppN f (args.map (·.instantiateRev env)))

/-- Read a saturated Core action. No action is reduced by delta or passed
    to the do reader. Only the operands enter the shared expression reader.
    The result is symbolic, with emitted Ap bindings in Reading.items. -/
partial def readCore (name : Name) (a : Array Expr) : ReadM Expr := do
  if name == ``Core.rangeMay || name == ``Core.rangePure then
    let err := mkApp (mkConst ``List [0]) (mkConst ``Nat)
    if name == ``Core.rangePure then
      let st ← get
      let key := (mkAppN (mkConst name) a).replace fun x => do
        if !x.isMVar then none else
          let (v,_,l) ← st.atoms[x.mvarId!]?
          return mkApp2 (mkConst `Adder.Read.atomKey) (mkRawNatLit l) v
      if let some v := st.pureLoops[key]? then return v
      let out := (← aloop #[] a err).appArg!
      if a[0]!.isConstOf ``Nat then modify fun s => {s with pureLoops := s.pureLoops.insert key out}
      return out
    if (← get).arr then return ← aloop #[] a err
    if !known a[1]! || (← mayLeave a[3]!) then return ← loop #[] a (some err)
    return ← head #[] (← headFormAll (mkAppN (mkConst name) a))
  let cd := a.back!
  unless some cd == (← get).call && (← get).arr do
    throwError "Core action {name} requires the current Call and Ap reader"
  let err := mkApp (mkConst ``List [0]) (mkConst ``Nat)
  let ok (ty v : Expr) := mkApp3 (mkConst ``Except.ok [0,0]) err ty v
  let fail (ty e : Expr) := mkApp3 (mkConst ``Except.error [0,0]) err ty e
  let arg (i : Nat) := a[a.size - i - 2]!
  let word (v : Expr) : ReadM Expr := do return ok (mkConst ``Nat) (← named (← nat #[] v))
  let guardFail (c data : Expr) (rev := false) : ReadM Unit := do
    let some payload ← thrown (fail (mkConst ``Unit) data) | refuse data
    modify fun s => {s with items := s.items.push (.throwIf c payload rev)}
  let load (arr i : Expr) (v : Option Expr) : ReadM Expr := do
    let t ← headForm (← inferType arr)
    let base ← arrv #[] arr
    let i ← named (← nat #[] i)
    let slot ← arrNo #[] base
    let len ← wbind (mkApp (mkConst ``WOp.alen) slot)
    let index := (← nat #[] i).1
    let c := mkApp2 (mkConst ``Cnd.lt) index len
    guardFail c (mkApp (mkConst ``Surface.panicPayload) (mkRawNatLit 0x32)) true
    if let some x := v then
      let out ← arrvHead (mkApp4 (mkConst ``Array.set! [0]) t.appArg! base i x)
      return ok t out
    let out ← newAtom (← wbind (mkApp2 (mkConst ``WOp.aget) slot index)) false
    if name == ``Core.tableGet then
      if let some (bound, _) ← tableCertificate? arr then
        return ← word (mkApp2 (mkConst ``wmod) out bound)
    return ok t.appArg! (← stateValue t.appArg! #[out])
  let pre (p input lane : Expr) : ReadM Expr := do
    let t := mkApp (mkConst ``Option [0]) (mkConst ``Nat)
    let x := if lane.rawNatLit? == some 0 || lane.nat? == some 0 then
        mkApp3 (mkConst ``precompileWord) cd p input
      else mkApp4 (mkConst ``Kernel.preAt) cd p input lane
    return ok t (← preProjections x)
  match name with
  | ``Core.ret => return ok a[2]! (arg 0)
  | ``Core.fail => return fail a[2]! (arg 0)
  | ``Core.seq =>
    -- A seqStep may carry a local only until this turn ends. Distribute
    -- the final projection while each arm still has a concrete constructor.
    let action := (arg 1).consumeMData
    if action.isAppOf ``Core.seqStep && (action.getArg! 3).isAppOf ``Core.branch then
      let b := (action.getArg! 3).getAppArgs
      let side := fun arm =>
        let turn := mkAppN action.getAppFn (action.getAppArgs.set! 3 arm)
        mkAppN (mkConst ``Core.seq) (a.pop.set! 4 turn)
      let choice := ((b.set! 1 a[3]!).set! 4 (side b[4]!)).set! 5 (side b[5]!)
      return ← readCore ``Core.branch (choice.push cd)
    let x ← head #[] (applyCall (arg 1) cd)
    let x ← if x.isAppOf ``Except.ok || x.isAppOf ``Except.error then pure x else headForm x
    if x.isAppOf ``Except.error then return fail a[3]! x.appArg!
    unless x.isAppOf ``Except.ok do refuse x "expected a Core action"
    let v ← bind #[] a[2]! x.appArg!
    head #[] (applyCall ((arg 0).beta #[v]) cd)
  | ``Core.seqStep =>
    let x := (arg 1).consumeMData
    if x.isAppOf ``Core.seqStep || x.isAppOf ``Core.seq then
      -- Reassociate the remainder before joining, so the break flag
      -- never has to be decoded back into a source constructor.
      let k := x.appArg!
      let ty := if x.isAppOf ``Core.seqStep then a[2]! else x.getArg! 2
      let rest ← withLocalDeclD `s ty fun v => do
        let next := mkAppN (mkConst ``Core.seqStep) (a.pop.set! 3 (k.beta #[v]))
        mkLambdaFVars #[v] next
      return ← head #[] (applyCall (mkApp x.appFn! rest) cd)
    if x.isAppOf ``Core.branch then
      -- Push just the remaining turn through this split. A break never
      -- executes it and a local introduced in an arm cannot escape.
      let side := fun arm => mkAppN (mkConst ``Core.seqStep) (a.pop.set! 3 arm)
      let b := x.getAppArgs
      return ← readCore ``Core.branch ((b.set! 4 (side b[4]!)).set! 5 (side b[5]!) |>.push cd)
    let v ← head #[] (applyCall x cd)
    if v.isAppOf ``Except.error then return v
    let t := v.appArg!
    if t.isAppOf ``Core.LoopStep.brk then return v
    unless t.isAppOf ``Core.LoopStep.cont do refuse t "expected a Core turn"
    head #[] (applyCall ((arg 0).beta #[t.appArg!]) cd)
  | ``Core.req =>
    let b := arg 1
    let c ← if b.isAppOf ``coreFlag then do
        pure (mkApp2 (mkConst ``Cnd.eq) (← nat #[] b.appArg!).1 (literal 0))
      else test (← mkEq (mkApp (mkConst ``Bool.not) b) (mkConst ``Bool.true))
    guardFail c (arg 0)
    return ok (mkConst ``Unit) (mkConst ``Unit.unit)
  | ``Core.branch =>
    let t := mkApp2 (mkConst ``Except [0,0]) err a[1]!
    if known (arg 3) then
      let yes ← closed Bool (mkApp2 (mkConst ``Decidable.decide) (arg 3) (arg 2))
      return ← head #[] (applyCall (arg (if yes then 1 else 0)) cd)
    mayIf #[] #[t,arg 3,arg 2,applyCall (arg 1) cd,applyCall (arg 0) cd] true
  | ``Core.forLoop =>
    aloop #[] #[a[2]!,arg 2,arg 1,arg 0] err (some cd)
  | ``Core.call =>
    let v ← head #[] (arg 0)
    if v.isAppOf ``Except.ok || v.isAppOf ``Except.error then return v
    headForm v
  | ``Core.arrNew =>
    let t := mkApp (mkConst ``Array [0]) a[2]!
    return ok t (← arrvHead (mkApp3 (mkConst ``Array.replicate [0]) a[2]! (arg 1) (arg 0)))
  | ``Core.arrGet | ``Core.tableGet => load (arg 1) (arg 0) none
  | ``Core.arrSet => load (arg 2) (arg 1) (some (arg 0))
  | ``Core.callWord => word (mkApp2 (mkConst ``Call.word) cd (arg 0))
  | ``Core.callSize => word (mkApp (mkConst ``dataSize) cd)
  | ``Core.callValue => word (mkApp (mkConst ``callValue) cd)
  | ``Core.hash => word (mkApp2 (mkConst ``keccak) cd (arg 0))
  | ``Core.hashPrefix =>
    let input ← mkAppM ``HAppend.hAppend #[mkApp (mkConst ``wordBytes) (arg 2),
      mkApp3 (mkConst ``dataBytes) cd (arg 1) (arg 0)]
    word (mkApp2 (mkConst ``keccakBytes) cd input)
  | ``Core.hashPacked => word (mkApp2 (mkConst ``keccakOf) cd (arg 0))
  | ``Core.hashData => word (mkApp2 (mkConst ``keccakBytes) cd (mkApp3 (mkConst ``dataBytes) cd (arg 1) (arg 0)))
  | ``Core.hashArray => word (mkApp2 (mkConst ``keccakBytes) cd
      (mkApp4 (mkConst ``arrBytes) (arg 3) (arg 2) (arg 1) (arg 0)))
  | ``Core.precompile => pre (arg 1) (arg 0) (mkRawNatLit 0)
  | ``Core.preData => pre (arg 3) (mkApp3 (mkConst ``dataBytes) cd (arg 2) (arg 1)) (arg 0)
  | ``Core.preArray => pre (arg 4) (mkApp4 (mkConst ``arrBytes) (arg 3) (arg 2) (arg 1) (mkRawNatLit 32)) (arg 0)
  | ``Core.prePrefix => pre (arg 3) (mkApp2 (mkConst ``prefixBytes) (arg 2) (arg 1)) (arg 0)
  | ``Core.caseOption =>
    let x ← head #[] (arg 2)
    let no := applyCall (arg 1) cd
    if x.isAppOf ``Option.none then return ← head #[] no
    unless x.isAppOf ``Option.some || x.isAppOf ``tagged do refuse x "expected an optional result"
    let yes := applyCall ((arg 0).beta #[x.appArg!]) cd
    if x.isAppOf ``Option.some then return ← head #[] yes
    let p ← mkEq (x.getArg! 1) (mkRawNatLit 0)
    mayIf #[] #[← inferType no, p, ← mkDecide p, no, yes] true
  | ``Core.expect =>
    let x ← head #[] (arg 1)
    if x.isAppOf ``Option.none then return fail a[2]! (arg 0)
    if x.isAppOf ``tagged then
      guardFail (mkApp2 (mkConst ``Cnd.eq) (← nat #[] (x.getArg! 1)).1 (literal 0)) (arg 0)
    else unless x.isAppOf ``Option.some do refuse x "expected an optional result"
    return ok a[2]! x.appArg!
  | _ => throwError "unsupported Core action {name}"

/-- A side of a choice between outcomes, as a `Prog`: its requirements,
    then what it returns, or a choice again. -/
partial def side (env : Array Expr) (e : Expr) : ReadM Expr := do
  let v ← head env e
  if v.isAppOf ``Prog.req || v.isAppOf ``Prog.choice then return v
  unless v.isAppOfArity ``Outcome.returns 1 do
    refuse v "a function that returns an Outcome ends in `.returns`"
  return mkApp (mkConst ``Prog.ret) (← mkListLit (mkConst ``E) (← items (← head #[] v.appArg!)))

/-- A choice between outcomes by whether a number not known is zero,
    `args` being those of the `ite`. Each side is read as one, the side
    where the number is not zero first, and what is bound on the way
    joins the body before the choice: a binding cannot fail. -/
partial def choice (env : Array Expr) (args : Array Expr) : ReadM Expr := do
  let prop := args[1]!.instantiateRev env
  let how := "a choice between outcomes is by a number: `if t = 0` or `if t ≠ 0`"
  let equation (p : Expr) : Option (Expr × Expr) :=
    if p.isAppOfArity ``Eq 3 then some (p.appFn!.appArg!, p.appArg!) else none
  let (ne, sides) :=
    if prop.isAppOfArity ``Ne 3 then (true, some (prop.appFn!.appArg!, prop.appArg!))
    else if prop.isAppOfArity ``Not 1 then (true, equation prop.appArg!)
    else (false, equation prop)
  let some (t, zero) := sides | refuse prop how
  unless (← headForm (← inferType t)).isConstOf ``Nat && known zero do refuse prop how
  unless (← number zero) == 0 do refuse prop how
  let (c, _) ← nat #[] t
  -- The test under a name: each requirement of a side reads it.
  let c ← if c.isAppOf ``E.var || c.isAppOf ``E.arg then pure c else do
    let d := (← get).depth
    modify fun s => { s with items := s.items.push (.bind c), depth := d + 1 }
    pure (mkApp (mkConst ``E.var) (mkRawNatLit d))
  let was := (← get).side
  modify fun s => { s with side := true }
  let a ← side env (if ne then args[3]! else args[4]!)
  let b ← side env (if ne then args[4]! else args[3]!)
  modify fun s => { s with side := was }
  unless returned a == returned b do
    throwError "the reader cannot read a choice between outcomes: one side returns {returned a} numbers {""
      }and the other {returned b}"
  return mkApp4 (mkConst ``Prog.choice) (bool ne) c a b

/-- Notes the name `x`, a number not known, was bound under. -/
partial def called (x : Expr) (n : Name) : ReadM Unit := do
  if let .mvar m := x then
    unless n.hasMacroScopes || (← get).names.contains m do
      modify fun s => { s with names := s.names.insert m n }

/-- A term as its function wrote it, as far as that is known: each number
    not known under the name it was bound with. -/
partial def written (e : Expr) : ReadM String := do
  let names := (← get).names
  let shown := e.replace fun x =>
    if x.isMVar then some (mkConst ((names[x.mvarId!]?).getD `_)) else none
  return toString (← withOptions (pp.fieldNotation.set · false) (ppExpr shown))

/-- Whether a side of an `if` being read stops at what was kept under `m`. -/
partial def stopsAt (m : MVarId) : ReadM Bool := do
  match (← get).stops with
  | some kept => return kept.contains m && givesMay (← m.getType)
  | none => return false

/-- A side of an `if` of a `do` function has come to the rest of the
    function, kept under `fn`: the call of it, each number it is given
    under a name, for the `if` to join. -/
partial def stopped (env : Array Expr) (fn : Expr) (args : Array Expr) : ReadM Expr := do
  let mut given := #[]
  for arg in args do
    let arg := arg.instantiateRev env
    if (← headForm (← inferType arg)).isConstOf ``Nat then given := given.push (← atomOf (← nat #[] arg))
    else if (← get).arr && isArr (← headForm (← inferType arg)) then given := given.push (← arrv #[] arg)
    else given := given.push arg
  return mkAppN fn given

/-- A number as an atom not known: a variable, an argument or a number
    as it is, and anything else under a new binding. -/
partial def atomOf (v : Expr × Bool) : ReadM Expr := do
  let (e, field) := v
  if isAtom e then return ← newAtom e field
  let d := (← get).depth
  modify fun s => { s with items := s.items.push (.bind e), depth := d + 1 }
  newAtom (mkApp (mkConst ``E.var) (mkRawNatLit d)) field

/-- The test of an `if` of a `do` function as a `Cnd`: `<`, `≤`, `=` and
    `≠` of two numbers, the same turned round, and `¬`, `∨` and `∧` of tests. -/
partial def test (p : Expr) : ReadM Expr := do
  let how := "a `do` function tests two numbers with `<`, `≤`, `>`, `≥`, `=` or `≠`, and such tests with `¬`, `∨` or `∧`"
  let two (ctor : Name) (a b : Expr) : ReadM Expr := do
    unless (← headForm (← inferType a)).isConstOf ``Nat do refuse p how
    return mkApp2 (mkConst ctor) (← nat #[] a).1 (← nat #[] b).1
  let args := p.getAppArgs
  if p.isAppOfArity ``Eq 3 && args[0]!.isConstOf ``Bool && args[2]!.isConstOf ``Bool.true then
    let neg := args[1]!.isAppOf ``Bool.not
    let x := if neg then args[1]!.appArg! else args[1]!
    let d ← withCanUnfoldPred (fun _ c => pure (c.name != ``Decidable.decide)) (headForm x)
    if d.isAppOfArity ``Decidable.decide 2 then
      let c ← test (d.getArg! 0)
      return if neg then mkApp (mkConst ``Cnd.not) c else c
  if p.isAppOfArity ``Eq 3 && args[0]!.isConstOf ``Bool && args[2]!.isConstOf ``Bool.true &&
      (args[1]!.isMVar || args[1]!.isAppOf ``Bool.not) then
    let neg := args[1]!.isAppOf ``Bool.not
    return mkApp2 (mkConst ``Cnd.eq) (← nat #[] (if neg then args[1]!.appArg! else args[1]!)).1
      (mkApp (mkConst ``E.num) (mkRawNatLit (if neg then 0 else 1)))
  if p.isAppOfArity ``Not 1 then return mkApp (mkConst ``Cnd.not) (← test p.appArg!)
  if p.isAppOfArity ``Or 2 then return mkApp2 (mkConst ``Cnd.or) (← test args[0]!) (← test args[1]!)
  if p.isAppOfArity ``And 2 then return mkApp2 (mkConst ``Cnd.and) (← test args[0]!) (← test args[1]!)
  if p.isAppOfArity ``Ne 3 then return mkApp (mkConst ``Cnd.not) (← two ``Cnd.eq args[1]! args[2]!)
  if let some (a, b) ← natEq? p then return ← two ``Cnd.eq a b
  if p.isAppOfArity ``LT.lt 4 then return ← two ``Cnd.lt args[2]! args[3]!
  if p.isAppOfArity ``LE.le 4 then return ← two ``Cnd.le args[2]! args[3]!
  if p.isAppOfArity ``GT.gt 4 then return ← two ``Cnd.lt args[3]! args[2]!
  if p.isAppOfArity ``GE.ge 4 then return ← two ``Cnd.le args[3]! args[2]!
  refuse p how

/-- The bytes a `throw` raises, where a side of an `if` is nothing else. -/
partial def thrown (v : Expr) : ReadM (Option (List Nat × List Expr)) := do
  unless v.isAppOfArity ``Except.error 3 do return none
  let bytes := v.appArg!
  -- Turn and call witnesses carry fixed revert bytes. Preserve the compact
  -- selector/operand encoding at the entry and for runtime operands.
  let st ← get
  -- Keep constant Panic bytes on the failing edge. Materializing the
  -- code as a variable here would force the array operation into a join.
  let panic := bytes.isAppOfArity ``errorPayload 2 && bytes.appFn!.appArg!.nat? == some 0x4e487b71
  if bytes.isAppOfArity ``errorPayload 2 && !(known bytes && (panic || st.level > 0 || !st.caller.isAnonymous)) then
    let code ← closed Nat bytes.appFn!.appArg!
    let args ← items (← head #[] bytes.appArg!)
    let vars ← args.mapM fun x => if x.isAppOf ``E.var then pure x else wbind (mkApp (mkConst ``WOp.of) x)
    return some (selectorBytes code, vars)
  unless known bytes do refuse bytes "the bytes of a revert are fixed"
  try return some (← closed (List Nat) bytes, [])
  catch _ => refuse bytes

/-- A side of an `if` of a `do` function, read as a body of its own after
    the bindings before it: its items, and how it ends. It ends in bytes
    raised; or at the rest of the function, with the call of it; or in
    the numbers the function returns. Each number given is an atom. -/
partial def sideOf (env : Array Expr) (e : Expr) (through : Bool := false) :
    ReadM (Array Item × Option (List Nat × List Expr) × Option Expr × Array Expr × Option (Expr × Expr)) := do
  let outer ← get
  -- A terminal arm must join with a terminal arm, even inside another join.
  let stops := if through then #[] else outer.later.toArray.map fun kept => kept.1
  set { outer with items := #[], side := true, stops := some stops }
  let v ← head env e
  -- A side with nothing not known in it is Lean's to work out.
  let v ← if v.hasExprMVar then pure v else headForm v
  let v := turnResult v
  let mut (raised, rest, outs, turn) := (none, none, #[], none)
  if let some data ← thrown v then raised := some data
  else if !through && v.getAppFn.isMVar && (← get).later.contains v.getAppFn.mvarId! then
    rest := some v
    for arg in v.getAppArgs do
      if arg.isMVar && (← get).atoms.contains arg.mvarId! then
        let x := (← nat #[] arg).1
        outs := outs.push (if (← get).arr then valW x else x)
      else if arg.isMVar && (← get).aatoms.contains arg.mvarId! then outs := outs.push (valA (← arrNo #[] arg))
  else if (← get).arr && v.isAppOfArity ``Except.ok 3 then
    -- Of a function that keeps arrays: each thing given is a `Val`, and
    -- the end of a turn says first whether it breaks.
    if v.appArg!.isAppOfArity ``stepOf 3 then
      let x := v.appArg!
      turn := some (v.appFn!, x.getArg! 0)
      outs := #[valW (← nat #[] (x.getArg! 1)).1] ++ (← vals (x.getArg! 0) #[] (x.getArg! 2))
    else
      let x ← head #[] v.appArg!
      let broke := x.isAppOfArity ``ForInStep.done 2
      if x.isAppOfArity ``ForInStep.yield 2 || broke then
        turn := some (v.appFn!, x.appFn!.appArg!)
        outs := #[valW (mkApp (mkConst ``E.num) (mkRawNatLit (if broke then 1 else 0)))] ++
          (← vals x.appFn!.appArg! #[] x.appArg!)
      else
        let result ← headForm v.appFn!.appArg!
        if result.isAppOf ``List then outs := (← items x).toArray.map valW
        else outs ← vals result #[] x
  else if v.isAppOfArity ``Except.ok 3 then
    -- The end of a turn of a `for`, or of the function.
    let x ← head #[] v.appArg!
    let broke := x.isAppOfArity ``ForInStep.done 2
    let given ← if x.isAppOfArity ``stepOf 3 then do
        turn := some (v.appFn!, x.getArg! 0)
        pure ((← nat #[] (x.getArg! 1)).1 :: (← leaves x.appArg!))
      else if x.isAppOfArity ``ForInStep.yield 2 || broke then do
        turn := some (v.appFn!, x.appFn!.appArg!)
        let state ← leaves x.appArg!
        -- Where the turn may break or raise, it says first whether it breaks.
        if (← get).exits then pure (mkApp (mkConst ``E.num) (mkRawNatLit (if broke then 1 else 0)) :: state)
        else if broke then throwError "unexpected break in a non-exiting loop layout"
        else pure state
      else if (← headForm v.appFn!.appArg!).isAppOf ``List then items x
      else leaves x
    for item in given do
      let atom ← if isAtom item then pure item else do
        let d := (← get).depth
        modify fun s => { s with items := s.items.push (.bind item), depth := d + 1 }
        pure (mkApp (mkConst ``E.var) (mkRawNatLit d))
      outs := outs.push atom
  else refuse v "a side of an `if` of a `do` function raises, returns, or goes on with the rest of the function"
  let inner ← get
  -- Only the arm is guarded. A continuation after the join can share
  -- fallible helpers again unless the join itself is inside another arm.
  set { inner with items := outer.items, side := outer.side, stops := outer.stops,
                   tables := outer.tables, pureLoops := outer.pureLoops }
  return (inner.items, raised, rest, outs, turn)

/-- An `if` of a `do` function by a test not known, `args` being those of
    the `ite`. A side that only raises makes it a requirement, and the
    other side is read on. Else the two sides are joined: each is a body
    of its own, what they give is chosen by the test, and the rest of the
    function is read once, with those numbers. -/
partial def mayIf (env : Array Expr) (args : Array Expr) (direct := false) : ReadM Expr := do
  let cnd ← test (args[1]!.instantiateRev env)
  let before ← get
  let d := before.depth
  let top := before.stops.isNone && before.level == 0
  -- What a requirement that passed says, outside every `if`.
  let learn (c : Expr) : ReadM Unit := do
    if let some (s, g) := failed c then
      if top && isAtom s && isAtom g then modify fun st => { st with facts := st.facts.push (s, g) }
  let require (orElse : Bool) (data : List Nat × List Expr) (other : Expr) : ReadM Expr := do
    modify fun s => { s with items := s.items.push (.throwIf cnd data orElse) }
    learn (if orElse then mkApp (mkConst ``Cnd.not) cnd else cnd)
    head env other
  -- The test is a variable of the join; a requirement has none.
  modify fun s => { s with depth := d + 1 }
  let (ia, ra, ka, oa, ta) ← sideOf env args[3]! direct
  if let (some data, true) := (ra, ia.isEmpty) then
    modify fun s => { s with depth := d, live := before.live }
    return ← require false data args[4]!
  let sb := (← get).depth
  modify fun s => { s with live := before.live }
  let (ib, rb, kb, ob, tb) ← sideOf env args[4]! direct
  if let (some data, true) := (rb, ib.isEmpty) then
    -- `if c then ... else throw`: the first side is read again, as the rest.
    let after ← get
    set { before with atoms := after.atoms, later := after.later, names := after.names }
    return ← require true data args[3]!
  -- One side ends and the other goes on: the rest is read as that side's.
  let (ia, ra, ka, oa, ta, ib, rb, kb, ob, tb, sb) ←
    if ka.map Expr.getAppFn != kb.map Expr.getAppFn then do
      let after ← get
      set { before with atoms := after.atoms, aatoms := after.aatoms, later := after.later, names := after.names,
                        depth := d + 1 }
      let (ia, ra, ka, oa, ta) ← sideOf env args[3]! true
      let sb := (← get).depth
      modify fun s => { s with live := before.live }
      let (ib, rb, kb, ob, tb) ← sideOf env args[4]! true
      pure (ia, ra, ka, oa, ta, ib, rb, kb, ob, tb, sb)
    else pure (ia, ra, ka, oa, ta, ib, rb, kb, ob, tb, sb)
  let result ← headForm (← headForm (args[0]!.instantiateRev env)).appArg!
  if (← get).arr then
    -- An array a side gives stands no longer: the one chosen does.
    let given := (oa ++ ob).filterMap fun v => if v.isAppOf ``Val.a then varNo? v.appArg! else none
    modify fun s => { s with live := before.live.filter (!given.contains ·) }
    return ← ajoin result cnd (d + 1) sb ia ra ka oa ta ib rb kb ob tb
  -- A side that raises after bindings gives numbers no one reads.
  let never := mkApp2 (mkConst ``Cnd.eq) (mkApp (mkConst ``E.num) (mkRawNatLit 0)) (mkApp (mkConst ``E.num) (mkRawNatLit 0))
  let m := if ra.isSome then ob.size else oa.size
  let zeros := (Array.replicate m (mkApp (mkConst ``E.num) (mkRawNatLit 0))).toList
  let body (items : Array Item) (raised : Option (List Nat × List Expr)) (outs : Array Expr) : ReadM Expr :=
    match raised with
    | some data => assembleDp (items.push (.throwIf never data)) zeros
    | none => assembleDp items outs.toList
  unless ra.isSome || rb.isSome || oa.size == ob.size do
    throwError "the reader cannot read an `if` of a `do` function: one side gives {oa.size} numbers {""
      }to what follows and the other {ob.size}"
  let a ← body ia ra oa
  let b ← body ib rb ob
  let db := (← get).depth
  let mut chosen := #[]
  for j in [:m] do chosen := chosen.push (← newAtom (mkApp (mkConst ``E.var) (mkRawNatLit (db + j))) false)
  modify fun s => { s with items := s.items.push (.join cnd a b m), depth := db + m }
  if let (some data, some _) := (ra, rb) then
    -- Both paths have already failed. Tell the enclosing side that no
    -- result shape is available here.
    return mkApp3 (mkConst ``Except.error [0,0]) (mkApp (mkConst ``List [0]) (mkConst ``Nat)) result
      (← mkListLit (mkConst ``Nat) (data.1.map mkRawNatLit))
  match ka.orElse fun _ => kb with
  | some call =>
    -- The rest, once: each number a side gave is the one chosen.
    let mut j := 0
    let mut given := #[]
    for arg in call.getAppArgs do
      if arg.isMVar && (← get).atoms.contains arg.mvarId! then
        given := given.push chosen[j]!
        j := j + 1
      else given := given.push arg
    head #[] (mkAppN call.getAppFn given)
  | none =>
    -- Both sides end a turn of a `for`: the next state is what is chosen.
    if let some (ok, σ) := ta.orElse fun _ => tb then
      if chosen.isEmpty then refuse ok "a turn of a `for` leaves a state"
      -- Whether it breaks is the first number chosen.
      if (← get).exits then
        return mkApp ok (mkApp3 (mkConst ``stepOf) σ chosen[0]! (tuple (chosen.extract 1 chosen.size)))
      return mkApp ok (mkApp2 (mkConst ``ForInStep.yield [0]) σ (tuple chosen))
    -- Both sides return: the function returns what is chosen.
    let x ← if result.isAppOf ``List then mkListLit (mkConst ``Nat) chosen.toList
      else if nominal result then stateValue result chosen else pure (tuple chosen)
    return mkApp3 (mkConst ``Except.ok [0, 0]) (mkApp (mkConst ``List [0]) (mkConst ``Nat)) result x

/-- The body of the function `f` (bound in `fenv`), its parameters bound to
    the arguments from number `i` on (bound in `aenv`). -/
partial def enter (fenv : Array Expr) (f : Expr) (aenv : Array Expr) (args : Array Expr) (i : Nat) :
    ReadM Expr := do
  if i == args.size then return ← head fenv f
  match f with
  | .mdata _ b => enter fenv b aenv args i
  | .lam _ type body _ =>
    let x ← bind aenv (type.instantiateRev fenv) args[i]!
    called x f.bindingName!.eraseMacroScopes
    enter (fenv.push x) body aenv args (i + 1)
  | _ =>
    if i + 1 == args.size then
      let x := args[i]!.instantiateRev aenv
      -- A View tail call needs its Call before we inspect the retained
      -- frame. Seen partially applied, it looks like a scalar function.
      let env ← getEnv
      let direct := f.getAppFn.constName?.any fun n =>
        n.getPrefix == `Adder.Core || plainFn.hasTag env n
      if (← get).call == some x && (direct || f.isLet) then
        return ← head #[] (applyCall (f.instantiateRev fenv) x)
    let g ← head fenv f
    unless g.isLambda || g.getAppFn.isConst do refuse g "it is not a function"
    head #[] (mkAppN g (args[i:].toArray.map (·.instantiateRev aenv)))

/-- A call of the function `name`, kept as a function of the kernel. Its
    body is read once, where it is first called, on arguments that stand
    for themselves, as a body of its own: it sees nothing but them and the
    call, where it takes one, which must be the call the kernel's function
    is given. The arguments and the results are words. Nothing where the
    function is given only some of its arguments: then it is written out. -/
partial def call (name : Name) (us : List Level) (args : Array Expr) : ReadM (Option Expr) := do
  let fail {α : Type} (why : String) : ReadM α :=
    throwError "the reader cannot read a call of {name}, a function kept as one (`plain_fn`): {why}"
  let .defnInfo info ← getConstInfo name | fail "it is no definition"
  -- Which parameters are the call, the others being numbers.
  let (takes, results) ← forallTelescope info.type fun xs result => do
    let mut takes := #[]
    for x in xs do
      let type ← headForm (← inferType x)
      unless type.isConstOf ``Nat || type.isConstOf ``Call do fail "its parameters are not all numbers, or the call"
      takes := takes.push (type.isConstOf ``Call)
    let some results ← numbersIn result | fail "it returns neither a number nor a tuple of numbers"
    return (takes, results)
  if args.size < takes.size then return none
  if args.size > takes.size then fail "it is given more than it takes"
  if hasSmartUnfoldingDecl (← getEnv) name then fail "it is defined by recursion"
  for i in [:takes.size] do
    if takes[i]! then
      unless some args[i]! == (← get).call do fail "it is given a call that is not the one the function is given"
  let numbers := (args.zip takes).filterMap fun (arg, call) => if call then none else some arg
  let k := numbers.size
  let given ← numbers.mapM fun arg => do return (← nat #[] arg).1
  let idx ← match (← get).fns.find? (·.1 == name) with
    | some (_, idx, _, _, _) => pure idx
    | none =>
      -- The body, read on its own from parameters that are its first variables.
      let outer ← get
      set { outer with items := #[], depth := k, level := 0, side := false, carried := #[], chosen := #[] }
      let mut params := #[]
      for i in [:takes.size] do
        if takes[i]! then params := params.push args[i]!
        else params := params.push (← newAtom (mkApp (mkConst ``E.var) (mkRawNatLit (params.size - (takes.extract 0 i).count true))) false)
      let outs ← parts results #[] (mkAppN (info.value.instantiateLevelParams info.levelParams us) params)
      let inner ← get
      for item in inner.items do
        if item matches .req .. then fail "it requires"
      let body ← assemble inner.items (outs.toList.map (·.1))
      -- Its body comes after those of its own loops, which come after the
      -- functions read so far, those it calls among them.
      let loops := (inner.items.filter (· matches .loop ..)).size
      let idx := inner.bodies + loops
      set { outer with atoms := inner.atoms, later := inner.later, modulus := inner.modulus, residues := inner.residues,
                       fns := inner.fns.push (name, idx, k, results, body), bodies := idx + 1 }
      pure idx
  let d := (← get).depth
  modify fun s => { s with items := s.items.push (.call idx given results), depth := d + results }
  let mut out := #[]
  for j in [:results] do out := out.push (← newAtom (mkApp (mkConst ``E.var) (mkRawNatLit (d + j))) false)
  return some (tuple out)

/-- Check the failure arm before exposing status and data to the kernel program. -/
partial def preResult (discr failure : Expr) : ReadM Expr := do
  let name := discr.getAppFn.constName?.get!
  unless name == ``Precompiles.tryWord || (← headForm failure).isAppOf ``Except.error do
    refuse discr precompileFailure
  preProjections discr

partial def preProjections (discr : Expr) : ReadM Expr := do
  let name := discr.getAppFn.constName?.get!
  let a := discr.getAppArgs
  unless a.size == (if name == ``precompileWord || name == ``Precompiles.tryWord then 3 else 4) && (← sameChain a[0]!) do
    refuse discr "expected the call passed to this function"
  let p ← if name == ``modexpWord then pure (Lean.mkConst ``Precompile.modexp) else headForm a[1]!
  unless p.isConst && known p do refuse p "expected a fixed precompile"
  let lane ← if isLane name then number a[3]! else pure 0
  if isLane name && (lane == 0 || lane > 8) then
    throwError "precompile output lane {lane} is outside the supported range 1 to 8"
  if name != ``modexpWord && a[2]!.isAppOfArity ``arrBytes 4 then
    let bs := a[2]!
    unless known bs.appArg! && (← number bs.appArg!) == 32 do refuse bs "expected full array words"
    let arr ← arrNo #[] (bs.getArg! 0)
    let start := (← nat #[] (bs.getArg! 1)).1
    let count := (← nat #[] (bs.getArg! 2)).1
    let projection (status : Bool) : ReadM Expr := do
      newAtom (← wbind (mkApp6 (mkConst ``WOp.apre) p (toExpr status) arr start count (mkRawNatLit (if status then 0 else lane)))) false
    let flag ← projection true
    return mkApp3 (mkConst ``tagged) (mkConst ``Nat) flag (← projection false)
  if name != ``modexpWord && a[2]!.isAppOfArity ``prefixBytes 2 then
    let arr ← arrNo #[] (a[2]!.getArg! 0)
    let len := (← nat #[] a[2]!.appArg!).1
    let projection (status : Bool) : ReadM Expr := do
      newAtom (← wbind (mkApp5 (mkConst ``WOp.bpre) p (toExpr status) arr len (mkRawNatLit (if status then 0 else lane)))) false
    let flag ← projection true
    return mkApp3 (mkConst ``tagged) (mkConst ``Nat) flag (← projection false)
  let (data, xs) ← preInput (← get).call.get! (if name == ``modexpWord then none else some a[2]!) a
  if lane > 0 && !data then refuse discr "wide results require a word array or calldata slice"
  let terms := xs.foldr (fun x rest => mkApp2 (mkConst ``E.more) x rest) (mkConst ``E.last)
  let projection (status : Bool) : ReadM Expr := do
    newAtom (← wbind (mkApp5 (mkConst ``WOp.pre) p (toExpr status) (toExpr data) terms (mkRawNatLit (if status then 0 else lane)))) false
  let flag ← projection true
  pure <| mkApp3 (mkConst ``tagged) (mkConst ``Nat) flag (← projection false)

/-- A `match`: Lean finds the arm from what the discriminants are built
    with, and the reader enters that arm with what they hold. -/
partial def arm (env : Array Expr) (name : Name) (us : List Level) (info : MatcherInfo)
    (args : Array Expr) : ReadM Expr := do
  let first := info.numParams + 1 + info.numDiscrs
  let alts := info.altInfos.size
  if args.size < first + alts then return (mkAppN (mkConst name us) args).instantiateRev env
  let mut front := args[:info.numParams + 1].toArray.map (·.instantiateRev env)
  for discr in args[info.numParams + 1:first] do
    let discr := discr.instantiateRev env
    if (← get).arr && info.numDiscrs == 1 && discr.getAppFn.constName?.any isPrecompileCall then
      let failure := mkAppN (mkConst name us) ((args.map (·.instantiateRev env)).set! (first - 1)
        (mkApp (mkConst ``Option.none [0]) (mkConst ``Nat)))
      let result ← preResult discr failure
      front := front.push result
    else
      if !known discr && (← headForm (← inferType discr)).isAppOf ``Except then
        checkPrecompileCatch discr
      front := front.push (← if known discr then pure discr else do bind #[] (← inferType discr) discr)
  if info.numDiscrs == 1 && front.back!.isAppOf ``tagged then
    let x := front.back!
    let branch := fun v => mkAppN (mkConst name us)
      ((args.map (·.instantiateRev env)).set! (first - 1) v)
    let no := branch (mkApp (mkConst ``Option.none [0]) (x.getArg! 0))
    let yes := branch (mkApp2 (mkConst ``Option.some [0]) (x.getArg! 0) x.appArg!)
    let p := mkApp3 (mkConst ``Eq [1]) (mkConst ``Nat) (x.getArg! 1) (mkRawNatLit 0)
    if (← headForm (← inferType no)).isConstOf ``Nat then
      let c := mkApp2 (mkConst ``weq) (x.getArg! 1) (mkRawNatLit 0)
      return mkApp3 (mkConst ``choose) c no yes
    return ← mayIf #[] #[← inferType no, p, mkConst ``True.intro, no, yes]
  let matcher ← instantiateValueLevelParams (← getConstInfo name) us
  let partly := mkAppN matcher front
  let (taken, held) ← forallBoundedTelescope (← inferType partly) (some alts) fun hs _ => do
    let chosen ← headForm (mkAppN partly hs)
    let some taken := hs.findIdx? (· == chosen.getAppFn)
      | refuse front[info.numParams + 1]! "which arm of a match it takes is not known as the function is read"
    return (taken, chosen.getAppArgs)
  -- The arm takes what the pattern binds; anything after the arms is an
  -- argument of what the `match` gives.
  enter env args[first + taken]! #[] (held ++ args[first + alts:].toArray.map (·.instantiateRev env)) 0

/-- What a variable of this type is bound to, from `e`: a number under a
    name; a function, or the rest of a body that may revert, kept to be
    read where it is used; and anything else taken apart as far as it is
    built, each number in it under a name. -/
partial def bind (env : Array Expr) (type : Expr) (e : Expr) : ReadM Expr := do
  let type ← headForm type
  -- Keep the oracle projection opaque until a primitive checks its origin.
  if type.isConstOf ``Chain || type.isConstOf ``ChainCtx then return e.instantiateRev env
  if type.isConstOf ``Nat then return ← named (← nat env e)
  if (← get).arr && isArr type then return ← arrv env e
  -- Byte slices are consumed by the hash. Binding their list elements
  -- here would expand the division in wordBytes or project Call.data.
  if (← get).arr && type.isAppOf ``List then
    let bytes := e.instantiateRev env
    if bytes.isAppOf ``errorPayload || bytes.isAppOf ``lowBytes || bytes.isAppOf ``dataBytes || bytes.isAppOf ``bytesAt then return bytes
  if type.isForall && givesMay type then return ← keep env type e
  if known e then return e
  if type.isForall || type.isConstOf ``Outcome then return ← keep env type e
  if type.isConstOf ``Bool then return e.instantiateRev env
  if type.isSort || (← isProp type) then return e.instantiateRev env
  apart (← head env e)

/-- A value with each number in it under a name. -/
partial def apart (v : Expr) : ReadM Expr := do
  unless v.hasExprMVar do return v
  let .const c us := v.getAppFn | return v
  let some (.ctorInfo info) := (← getEnv).find? c | return v
  let args := v.getAppArgs
  unless args.size == info.numParams + info.numFields do return v
  let params := args[:info.numParams].toArray
  let type ← instantiateForall (info.type.instantiateLevelParams info.levelParams us) params
  return mkAppN (mkAppN v.getAppFn params) (← bindAll type args[info.numParams:].toArray)

/-- The arguments of a function of this type, each bound as its type says. -/
partial def bindAll (type : Expr) (args : Array Expr) : ReadM (Array Expr) := do
  let mut type := type
  let mut bound := #[]
  for arg in args do
    unless type.isForall do type ← headForm type
    let .forallE _ domain rest _ := type | refuse type "it takes no argument"
    let x ← bind #[] domain arg
    bound := bound.push x
    type := rest.instantiate1 x
  return bound

/-- A number as an `E`, and whether it is a field element. -/
partial def nat (env : Array Expr) (e : Expr) : ReadM (Expr × Bool) := do
  let v ← head env e
  atHead v (natHead v)

partial def natHead (v : Expr) : ReadM (Expr × Bool) := do
  if v.isConstOf ``Bool.true || v.isConstOf ``Bool.false then
    return (mkApp (mkConst ``E.num) (mkRawNatLit (if v.isConstOf ``Bool.true then 1 else 0)), false)
  -- Nat's own `+`, `*` or `-`: a binding of a `do` function, which `Dp.fits`
  -- holds to the word's operation by a bound.
  if let some op := naturalOp v then
    if v.hasExprMVar then
      let shown ← written v
      unless (← get).may do
        throwError "{← arithmeticSite (← get).path op}the reader cannot read {shown}: Nat's own arithmetic is read in a function that returns {""
          }`May`. In any other write `wadd`, `wmul` or `wsub`"
      let (a, _) ← nat #[] (v.getArg! 4)
      let (b, _) ← nat #[] (v.getArg! 5)
      -- In a turn of a `for`, its `i`: the count less the turns left.
      -- A literal range with a helper exit is a real loop too. Carry the
      -- count so the same exact subtraction fact applies in either layout.
      let st ← get
      let a ← if op == ``NOp.sub && b == turnsLeft && st.counts == some a && (num? a).isSome then do
          let slot := (st.carried.idxOf? a).getD st.carried.size
          if slot == st.carried.size then modify fun s => { s with carried := s.carried.push a }
          pure (mkApp (mkConst ``E.var) (mkRawNatLit (carriedFrom + slot)))
        else pure a
      let st ← get
      let index := op == ``NOp.sub && b == turnsLeft && st.counts.isSome &&
        (var? a).any fun n => n ≥ carriedFrom && st.carried[n - carriedFrom]? == st.counts
      -- In an Ap, distinguish the range index from bounded Nat operations.
      if st.arr then
        unless index do
          -- For [lo:hi], the subtraction uses hi rather than the count.
          -- A calldata argument retains its word bound inside a turn.
          let a := if op == ``NOp.sub && isCarried a then
              let slot := (var? a).getD 0 - carriedFrom
              let input := do
                let v ← st.carried[slot]?
                let x ← if st.level == 1 then some v else do
                  let .mvar id := v | none
                  let (x, _, 0) ← st.atoms[id]? | none
                  some x
                st.inputs[← var? x]?
              input.getD a
            else a
          return (← wbind (mkApp3 (mkConst ``WOp.nat) (mkConst op) a b), false)
        modify fun s => { s with indexed := true }
        return (← wbind (mkApp (mkConst ``WOp.idx) (varNo ((var? a).getD 0))), false)
      if (← get).level > 0 && !index then
        throwError "{← arithmeticSite (← get).path op}the reader cannot read {shown} in a loop's body: Nat's own arithmetic is read outside loops, {""
          }but for the `i` of a `for i in [0:n]` and `n - i`"
      let exact := index || op == ``NOp.sub && (← get).facts.contains (b, a)
      let d := (← get).depth
      modify fun s => { s with items := s.items.push (.nat op exact a b), depth := d + 1,
                               natural := s.natural.push (d, shown, s.path, op) }
      return (mkApp (mkConst ``E.var) (mkRawNatLit d), false)
  -- What is read of an array the function keeps: a word under a name.
  if (← get).arr then
    if v.isAppOfArity ``GetElem?.getElem! 8 then
      unless isArr (← headForm (v.getArg! 0)) do refuse v "what is indexed is an array of numbers"
      let a ← arrNo #[] (v.getArg! 6)
      let i := (← nat #[] (v.getArg! 7)).1
      return (← wbind (mkApp2 (mkConst ``WOp.aget) a i), false)
    if v.isAppOfArity ``Array.size 2 then
      return (← wbind (mkApp (mkConst ``WOp.alen) (← arrNo #[] v.appArg!)), false)
    if v.isAppOfArity ``keccakBytes 2 then
      unless some (← headForm v.appFn!.appArg!) == (← get).call do refuse v "it is not the call the function is given"
      let raw := v.appArg!
      let pref := raw.isAppOfArity ``HAppend.hAppend 6 && (raw.getArg! 4).isAppOfArity ``wordBytes 1
      let slice := if pref then raw.appArg! else raw
      if slice.isAppOfArity ``dataBytes 3 || slice.isAppOfArity ``bytesAt 3 then
        let src := slice.getArg! 0
        let expected := if slice.isAppOf ``dataBytes then v.getArg! 0 else mkApp (mkConst ``Call.data) (v.getArg! 0)
        unless src == expected do refuse slice "it is not the data of the call the function is given"
        let x ← if pref then do
            let x := (← nat #[] (raw.getArg! 4).appArg!).1
            pure (mkApp2 (mkConst ``Option.some [0]) (mkConst ``E) x)
          else pure (mkApp (mkConst ``Option.none [0]) (mkConst ``E))
        let o := (← nat #[] (slice.getArg! 1)).1
        let n := (← nat #[] slice.appArg!).1
        return (← wbind (mkApp3 (mkConst ``WOp.dhash) o n x), false)
      if pref then
        let tail := raw.appArg!
        unless tail.isAppOfArity ``lowBytes 2 && known (tail.getArg! 0) do
          refuse tail "a word prefix can be followed by a fixed lowBytes slice"
        let n ← number (tail.getArg! 0)
        let part (x : Expr) (k : Nat) := do
          let cut ← mkAppM ``Prod.mk #[mkRawNatLit (32 - k), mkRawNatLit k]
          mkAppM ``Prod.mk #[x, cut]
        let first ← part (raw.getArg! 4).appArg! 32
        let last ← part tail.appArg! (min 32 n)
        let parts ← mkListLit (← inferType first) [first, last]
        return ← nat #[] (mkApp2 (mkConst ``keccakOf) (v.getArg! 0) parts)
      let bytes ← head #[] raw
      unless bytes.isAppOfArity ``arrBytes 4 do refuse v "the bytes hashed are `arrBytes` of an array"
      let a ← arrNo #[] (bytes.getArg! 0)
      let start := (← nat #[] (bytes.getArg! 1)).1
      let count := (← nat #[] (bytes.getArg! 2)).1
      unless known (bytes.getArg! 3) do refuse bytes "how many bytes of an entry are hashed is a number known"
      let width ← number (bytes.getArg! 3)
      return (← wbind (mkApp4 (mkConst ``WOp.ahash) a start count (mkRawNatLit width)), false)
  -- The turns left of a `for`, which are no more than its count.
  if v.isAppOfArity ``Min.min 4 then
    -- Neither is read as a number here: the body does not take the count
    -- along for this.
    let st ← get
    -- A count that is written out is that number.
    let standsFor (e : Expr) : ReadM (Option Expr) := do
      match ← head #[] e with
      | .mvar m => return st.atoms[m]?.map (·.1)
      | h => return (h.rawNatLit?.orElse fun _ => h.nat?).map fun c => mkApp (mkConst ``E.num) (mkRawNatLit c)
    if st.counts.isSome && (← standsFor (v.getArg! 2)) == some turnsLeft && (← standsFor (v.getArg! 3)) == st.counts then
      return (turnsLeft, false)
    unless st.arr do refuse v "`min` is read of the turns a `for` has left and its count"
    let a := (← nat #[] (v.getArg! 2)).1
    let b := (← nat #[] (v.getArg! 3)).1
    return (← wbind (mkApp2 (mkConst ``WOp.least) a b), false)
  -- What is read of the call the function is given.
  if v.isAppOfArity ``Call.word 2 then
    unless some (← headForm v.appFn!.appArg!) == (← get).call do refuse v "it is not the call the function is given"
    let (o, _) ← nat #[] v.appArg!
    -- At an offset that is known, a calldata word like an argument.
    if let some c := num? o then return (mkApp (mkConst ``E.arg) (mkRawNatLit c), false)
    return (mkApp (mkConst ``E.read) o, false)
  if v.isAppOfArity ``dataSize 1 || v.isAppOfArity ``callValue 1 then
    unless some (← headForm v.appArg!) == (← get).call do refuse v "it is not the call the function is given"
    return (mkConst (if v.isAppOfArity ``dataSize 1 then ``E.size else ``E.value), false)
  if v.isAppOfArity ``keccak 2 then
    unless ← sameChain (v.getArg! 0) do refuse v "it is not the call the function is given"
    match ← items (← head #[] v.appArg!) with
    | [a] => return (mkApp (mkConst ``E.hash1) a, false)
    | [a, b] => return (mkApp2 (mkConst ``E.hash2) a b, false)
    | _ => refuse v "a hash is of one word or of two"
  if v.isAppOfArity ``keccakOf 2 then
    unless ← sameChain (v.getArg! 0) do refuse v "it is not the call the function is given"
    let given ← hashParts (← head #[] v.appArg!)
    let pair := mkApp2 (mkConst ``Prod [0, 0]) (mkConst ``Nat) (mkConst ``Nat)
    let cuts := given.foldr (fun (_, start, len) rest =>
        mkApp3 (mkConst ``List.cons [0]) pair
          (mkApp4 (mkConst ``Prod.mk [0, 0]) (mkConst ``Nat) (mkConst ``Nat) (mkRawNatLit start) (mkRawNatLit len)) rest)
      (mkApp (mkConst ``List.nil [0]) pair)
    let words : Expr := given.foldr (fun part rest => mkApp2 (mkConst ``E.more) part.1 rest) (Lean.mkConst ``E.last)
    return (mkApp2 (mkConst ``E.hashOf) words cuts, false)
  unless v.hasExprMVar do
    -- A number known as the function is read: Lean computes it. Where it
    -- is an operation, what the operation takes must be words too.
    if let .const name _ := v.getAppFn then
      if isOperation name && name != ``entryAt && name != ``Mod.entry then
        for arg in v.getAppArgs do discard <| number arg
    return (mkApp (mkConst ``E.num) (mkRawNatLit (← number v)), false)
  if let .mvar m := v then
    let some (x, field, level) := (← get).atoms[m]? | refuse v
    if level == (← get).level then return (x, field)
    -- From outside the loop whose body this is: the body takes it along.
    -- Whether as a residue or as the word it is, is settled once the body
    -- is read; until then it counts as a field element.
    -- A grandparent slot is named by its origin until the parent
    -- captures it. Local slot numbers coincide across frames.
    let x := if level + 1 < (← get).level then v else x
    let at_ ← match (← get).carried.idxOf? x with
      | some i => pure i
      | none => modifyGet fun s => (s.carried.size, { s with carried := s.carried.push x })
    return (mkApp (mkConst ``E.var) (mkRawNatLit (carriedFrom + at_)), true)
  let .const name _ := v.getAppFn | refuse v "it is not a number written with the operations of Plain.lean"
  -- Field arithmetic names its modulus first, or is modulo p.
  let (name, operands, secondary) ← match modular.lookup name with
    | some same =>
      let some m := v.getAppArgs[0]? | refuse v
      unless known m do refuse m "a modulus is a number known as the function is read"
      pure (same, v.getAppArgs.extract 1 v.getAppNumArgs, ← wordModulus (← number m))
    | none =>
      let field := name == ``fadd || name == ``fmul || name == ``fneg || name == ``felt || name == ``entryAt
      pure (name, v.getAppArgs, ← if field then wordModulus P else pure none)
  if let some m := secondary then
    if name == ``entryAt then refuse v "a turn table needs the kernel's primary scalar modulus"
    let n := mkApp (mkConst ``E.num) (mkRawNatLit m)
    let reduce (x : Expr) := mkApp3 (mkConst ``E.op2) (mkConst ``Op.mod) x n
    match name, ← operands.mapM (nat #[]) with
    | ``felt, #[(a, _)] => return (reduce a, false)
    | ``fneg, #[(a, _)] =>
      return (reduce (mkApp3 (mkConst ``E.op2) (mkConst ``Op.sub) n (reduce a)), false)
    | _, #[(a, _), (b, _)] =>
      let op := if name == ``fadd then ``Op.addmod else ``Op.mulmod
      return (mkApp4 (mkConst ``E.op3) (mkConst op) a b n, false)
    | _, _ => refuse v
  if name == ``entryAt then
    let #[table, turn] := operands | refuse v
    unless known table do refuse table "a table is constants"
    let entries ←
      try closed (List Nat) table
      catch _ => refuse table
    for entry in entries do
      unless entry < 2 ^ 256 do throwError "the reader cannot read the number {entry}: a word is below 2^256"
    unless (← nat #[] turn).1 == turnsLeft do refuse v "a table is read by the turns a loop has left"
    return (mkApp (mkConst ``E.pick) (← mkListLit (mkConst ``Nat) (entries.map mkRawNatLit)), true)
  let args ← operands.mapM (nat #[])
  -- A field operation takes a word as an operand to read as a field element.
  match name, args with
  | ``felt, #[(a, _)] => return (mkApp (mkConst ``E.felt) a, true)
  | ``choose, #[(c, _), (x, kx), (y, ky)] => return (mkApp3 (mkConst ``E.ite) c x y, kx && ky)
  | ``fadd, #[(a, ka), (b, kb)] => return (mkApp4 (mkConst ``E.fadd) (bool !ka) (bool !kb) a b, true)
  | ``fmul, #[(a, ka), (b, kb)] => return (mkApp4 (mkConst ``E.fmul) (bool !ka) (bool !kb) a b, true)
  | ``fneg, #[(a, ka)] => return (mkApp2 (mkConst ``E.fneg) (bool !ka) a, true)
  | _, _ =>
    let some (_, op) := words.find? (·.1 == name)
      | refuse v "it is not a number written with the operations of Plain.lean"
    match args with
    | #[(a, _)] => return (mkApp2 (mkConst ``E.op1) (mkConst op) a, false)
    | #[(a, _), (b, _)] => return (mkApp3 (mkConst ``E.op2) (mkConst op) a b, false)
    | #[(a, _), (b, _), (c, _)] => return (mkApp4 (mkConst ``E.op3) (mkConst op) a b c, false)
    | _ => refuse v

/-- A word of a function that keeps arrays, bound to a `WOp`: the `E` it is. -/
partial def wbind (o : Expr) : ReadM Expr := do
  let d := (← get).depth
  modify fun s => { s with items := s.items.push (.wop o), depth := d + 1 }
  return mkApp (mkConst ``E.var) (mkRawNatLit d)

/-- An array the function keeps, as what stands for it: one bound before,
    a new one (`Array.replicate`), or one with an entry set (`set!`),
    under a new binding. A loop takes an outer array along, except
    for a literal, which gets a local binding by value. -/
partial def arrv (env : Array Expr) (e : Expr) : ReadM Expr := do
  let v ← head env e
  atHead v (arrvHead v)

partial def arrvHead (v : Expr) : ReadM Expr := do
  -- A closed application can still allocate mutable storage. Stop at
  -- the allocator before considering evaluation as a constant table.
  let v ← if known v && !isArrayOp (v.getAppFn.constName?.getD .anonymous) then
    withCanUnfoldPred (fun _ c => pure (!isArrayOp c.name)) (headForm v)
    else pure v
  let literal (xs : List Nat) : ReadM Expr := do
    if let some (_, a) := (← get).tables.find? (fun t => t.1 == xs) then return a
    unless xs.length < 2^32 && xs.all (· < 2^256) do
      refuse v "a literal array has fewer than 2^32 entries, each below 2^256"
    let o := mkApp (mkConst ``AOp.alit) (← mkListLit (mkConst ``Nat) (xs.map mkRawNatLit))
    let d := (← get).depth
    let a ← newArr d
    modify fun s => { s with items := s.items.push (.aop o), depth := d + 1,
                             live := s.live.erase d, tables := s.tables.push (xs, a), literals := s.literals.insert a.mvarId! xs }
    return a
  if let .mvar m := v then
    if let some xs := (← get).literals[m]? then return ← literal xs
    let some (j, level) := (← get).aatoms[m]? | refuse v "it is not an array the function keeps"
    if level == (← get).level then return v
    let at_ ← match (← get).acarried.idxOf? j with
      | some i => pure i
      | none => modifyGet fun s => (s.acarried.size, { s with acarried := s.acarried.push j })
    return ← newArr (acarriedFrom + at_)
  let bound (o : Expr) : ReadM Expr := do
    let d := (← get).depth
    modify fun s => { s with items := s.items.push (.aop o), depth := d + 1 }
    newArr d
  let element (x : Expr) : ReadM Expr := do
    let x ← if uintLimb (v.getArg! 0) then mkAppM ``Word256.val #[x] else pure x
    return (← nat #[] x).1
  if v.isAppOfArity ``Array.replicate 3 then
    let n := (← nat #[] (v.getArg! 1)).1
    let x ← element (v.getArg! 2)
    return ← bound (mkApp2 (mkConst ``AOp.anew) n x)
  if v.isAppOfArity ``Array.set! 4 then
    let base ← arrv #[] (v.getArg! 1)
    if base.isMVar && (← get).literals.contains base.mvarId! then
      refuse v "a literal array is read-only"
    let a ← arrNo #[] base
    let i := (← nat #[] (v.getArg! 2)).1
    let x ← element (v.getArg! 3)
    modify fun s => { s with live := s.live.filter fun j => some j != varNo? a }
    return ← bound (mkApp3 (mkConst ``AOp.aset) a i x)
  if known v then
    let xs ←
      try closed (Array Nat) v
      catch _ => refuse v "it is not a constant array of words"
    return ← literal xs.toList
  if v.isAppOfArity ``Array.mk 2 then
    let xs ← items v.appArg!
    let num := fun i => mkApp (mkConst ``E.num) (mkRawNatLit i)
    let mut a ← bound (mkApp2 (mkConst ``AOp.anew) (num xs.length) (num 0))
    for x in xs, i in [:xs.length] do
      let j ← arrNo #[] a
      modify fun s => { s with live := s.live.filter fun n => some n != varNo? j }
      a ← bound (mkApp3 (mkConst ``AOp.aset) j (num i) x)
    return a
  refuse v "an array is a literal, `Array.replicate n v`, `a.set! i v`, or one bound before"

/-- The variable an array is, marked. -/
partial def arrNo (env : Array Expr) (e : Expr) : ReadM Expr := do
  let .mvar m ← arrv env e | refuse e "it is not an array the function keeps"
  let some (j, _) := (← get).aatoms[m]? | refuse e "it is not an array the function keeps"
  return varNo j

/-- Flatten products in projection order. Absent payloads are all zero. -/
partial def vals (type : Expr) (env : Array Expr) (e : Expr) : ReadM (Array Expr) := do
  let t ← headForm type
  if nominal t then
    let val := mkAppN (mkConst (t.getAppFn.constName! ++ `val)) t.getAppArgs
    return #[valW (← nat #[] (mkApp val (e.instantiateRev env))).1]
  if t.isConstOf ``PUnit then return #[]
  if isArr t then return #[valA (← arrNo env e)]
  if t.isAppOf ``Prod then
    let (info, v) ← constructed (← head env e)
    unless info.name == ``Prod.mk do refuse v "expected a tuple"
    return (← vals (t.getArg! 0) #[] v.appFn!.appArg!) ++ (← vals t.appArg! #[] v.appArg!)
  if t.isAppOf ``Option then
    let v ← head env e
    let num := fun n => valW (mkApp (mkConst ``E.num) (mkRawNatLit n))
    if v.isAppOf ``Option.none then return Array.replicate (← kindsOf t).size (num 0)
    unless v.isAppOf ``Option.some || v.isAppOf ``tagged do refuse v "expected an option"
    let flag ← if v.isAppOf ``tagged then do pure (valW (← nat #[] (v.getArg! 1)).1) else pure (num 1)
    return #[flag] ++ (← vals t.appArg! #[] v.appArg!)
  if let some (ctor, fields) ← recordFields? t then
    let (info, v) ← constructed (← head env e)
    unless info.name == ctor do refuse v "expected a record"
    let mut out := #[]
    for field in fields, arg in v.getAppArgs[info.numParams:] do
      out := out ++ (← vals field #[] arg)
    return out
  return #[valW (← nat env e).1]

/-- A `for` of a function that keeps arrays, `args` being the type of its
    state, its count, where it starts and its step as `loopExc` has them:
    a loop whose state is numbers and arrays. The turn is read once, as a
    body of its own that ends in whether it breaks and the next state;
    the words and the arrays it takes from outside are listed, the count
    last of the words where the turn reads its `i`. -/
partial def aloop (env : Array Expr) (args : Array Expr) (raised : Expr) (coreCall : Option Expr := none) : ReadM Expr := do
  let fail {α : Type} (why : String) : ReadM α := throwError "the reader cannot read a loop: {why}"
  let count := (← nat env args[1]!).1
  let stateType ← headForm (args[0]!.instantiateRev env)
  let ks ← kindsOf stateType
  let k := ks.size
  let starts ← vals stateType env args[2]!
  let outer ← get
  -- Every array that stands is taken along, read by the turn or not:
  -- the code keeps what it knows of a region through a loop only so.
  let kept := outer.live.filter fun j => !starts.any fun v => v.isAppOf ``Val.a && varNo? v.appArg! == some j
  -- Translate inherited array slots through the immediate parent.
  let aatoms := outer.aatoms.fold (fun m id (j,l) =>
    if l < outer.level then m.insert id (acarriedFrom + outer.acarried.idxOf j, outer.level)
    else m) outer.aatoms
  set { outer with items := #[], depth := k, pureLoops := {}, level := outer.level + 1, side := false, carried := #[], aatoms, acarried := kept, chosen := #[],
                   stops := none, counts := some count, exits := true, indexed := false, live := #[], tables := #[] }
  let mut state := #[]
  for i in [:k] do
    state := state.push (← if ks[i]! then newArr i else newAtom (mkApp (mkConst ``E.var) (mkRawNatLit i)) false)
  modify fun s => { s with live := s.live ++ (Array.range kept.size).map (acarriedFrom + ·) }
  let step := args[3]!.instantiateRev env
  let input ← stateValue stateType state
  let v ← match coreCall with
    | none => head #[] (mkApp2 step (← newAtom turnsLeft false) input)
    | some cd => do
      let mut i := mkRawNatLit 0
      if !step.isLambda || step.bindingBody!.hasLooseBVar 0 then
        modify fun s => {s with indexed := true, carried := #[count]}
        i ← newAtom (← wbind (mkApp (mkConst ``WOp.idx) (varNo carriedFrom))) false
      head #[] (applyCall (step.beta #[i,input]) cd)
  -- After the last check, `pure (.yield ())` can be entirely known.
  let v ← if v.hasExprMVar then pure v else headForm v
  let v := turnResult v
  unless v.isAppOfArity ``Except.ok 3 do
    fail "a turn of a `for` ends in the next state or in `break`: this one raises wherever it goes"
  let mut mark := mkApp (mkConst ``E.num) (mkRawNatLit 0)
  let nexts ← if v.appArg!.isAppOfArity ``stepOf 3 then do
      mark := (← nat #[] (v.appArg!.getArg! 1)).1
      vals stateType #[] (v.appArg!.getArg! 2)
    else do
      let (info, next) ← constructed (← head #[] v.appArg!)
      if info.name == ``ForInStep.done then mark := mkApp (mkConst ``E.num) (mkRawNatLit 1)
      else unless info.name == ``ForInStep.yield do fail "a turn of a `for` ends in the next state or in `break`"
      vals stateType #[] next.appArg!
  let inner ← get
  -- The words taken from outside, the count last where the turn reads its `i`.
  let wc := inner.indexed
  let all := (List.range inner.carried.size).toArray
  let order := match wc, inner.carried.idxOf? count with
    | true, some c => (all.filter (· != c)).push c
    | _, _ => all
  -- With no state, ran projects the first carried word. Keep the count
  -- when even the turn itself takes no words.
  let witness := k == 0 && inner.carried.isEmpty
  let (nw, na) := (if witness then 1 else inner.carried.size, inner.acarried.size)
  -- The state first, then what is taken, words and arrays, then the turn's own.
  let to (n : Nat) : Nat :=
    if n ≥ acarriedFrom then k + nw + (n - acarriedFrom)
    else if n ≥ carriedFrom then k + (order.idxOf? (n - carriedFrom)).getD 0
    else if n ≥ k then n + nw + na else n
  let body := renumberFrame to (← assembleAp inner.items k (← apRet (#[valW mark] ++ nexts)))
  let at_ := outer.depth
  let cw := if witness then #[count] else (if wc then order.pop else order).map (inner.carried[·]!)
  set { outer with atoms := inner.atoms, aatoms := outer.aatoms.fold (fun all m v => all.insert m v) inner.aatoms,
                   later := inner.later, afns := inner.afns, natural := inner.natural, names := inner.names }
  let cw ← cw.mapM fun x => if x.isMVar then do pure (← nat #[] x).1 else pure x
  modify fun s => { s with items := outer.items.push (.afor count ks starts cw wc (inner.acarried.map varNo) body at_),
                           depth := at_ + k, live := kept }
  let mut ended := #[]
  for i in [:k] do
    ended := ended.push (← if ks[i]! then newArr (at_ + i)
      else newAtom (mkApp (mkConst ``E.var) (mkRawNatLit (at_ + i))) false)
  return mkApp3 (mkConst ``Except.ok [0, 0]) raised stateType (← stateValue stateType ended)

/-- The sides of an `if` of a function that keeps arrays, joined: each an
    `Ap` from the variable it starts at, what they give chosen by the
    test, and the rest read once with what is chosen. -/
partial def ajoin (result cnd : Expr) (sa sb : Nat) (ia : Array Item) (ra : Option (List Nat × List Expr)) (ka : Option Expr)
    (oa : Array Expr) (ta : Option (Expr × Expr)) (ib : Array Item) (rb : Option (List Nat × List Expr)) (kb : Option Expr)
    (ob : Array Expr) (tb : Option (Expr × Expr)) : ReadM Expr := do
  let fail {α : Type} (why : String) : ReadM α :=
    throwError "the reader cannot read an `if` of a function that keeps arrays: {why}"
  let ks := (if ra.isSome then ob else oa).map (·.isAppOf ``Val.a)
  unless rb.isSome || ks == ob.map (·.isAppOf ``Val.a) do
    fail "its sides do not give the same numbers and arrays to what follows"
  let db := (← get).depth
  -- Ap.req ends the selected arm after any earlier requirements. The
  -- unreachable return must still typecheck, without using sibling slots.
  let body (items : Array Item) (start stop : Nat) (raised : Option (List Nat × List Expr)) (outs : Array Expr) :
      ReadM Expr := do
    let some data := raised | assembleAp items start (← apRet outs)
    let zero := mkApp (mkConst ``E.num) (mkRawNatLit 0)
    let mut tail ← apRet (ks.map fun isArray => if isArray then valA (varNo stop) else valW zero)
    if ks.contains true then
      let empty := mkApp (mkConst ``AOp.alit) (← mkListLit (mkConst ``Nat) [])
      tail := mkApp3 (mkConst ``Ap.arr) (varNo stop) empty tail
    assembleAp (items.push (.throwIf (mkApp2 (mkConst ``Cnd.eq) zero zero) data)) start tail
  let a ← body ia sa sb ra oa
  let b ← body ib sb db rb ob
  let mut chosen := #[]
  for j in [:ks.size] do
    -- A number both sides give is that number: whether a turn breaks,
    -- where neither side does, stays the 0 that says no turn may.
    let same := ra.isNone && rb.isNone && (num? oa[j]!.appArg!).isSome &&
      num? oa[j]!.appArg! == num? ob[j]!.appArg!
    chosen := chosen.push (← if ks[j]! then newArr (db + j)
      else newAtom (if same then oa[j]!.appArg! else mkApp (mkConst ``E.var) (mkRawNatLit (db + j))) false)
  modify fun s => { s with items := s.items.push (.ajoin cnd a b ks db), depth := db + ks.size }
  if let (some data, some _) := (ra, rb) then
    -- Both paths have already failed. Tell the enclosing side that no
    -- result shape is available here.
    return mkApp3 (mkConst ``Except.error [0,0]) (mkApp (mkConst ``List [0]) (mkConst ``Nat)) result
      (← mkListLit (mkConst ``Nat) (data.1.map mkRawNatLit))
  match ka.orElse fun _ => kb with
  | some call =>
    let mut j := 0
    let mut given := #[]
    for arg in call.getAppArgs do
      if arg.isMVar && ((← get).atoms.contains arg.mvarId! || (← get).aatoms.contains arg.mvarId!) then
        given := given.push chosen[j]!
        j := j + 1
      else given := given.push arg
    head #[] (mkAppN call.getAppFn given)
  | none =>
    if let some (ok, σ) := ta.orElse fun _ => tb then
      if chosen.isEmpty then refuse ok "a turn of a `for` leaves a state"
      return mkApp ok (mkApp3 (mkConst ``stepOf) σ chosen[0]! (← stateValue σ (chosen.extract 1 chosen.size)))
    let x ← if result.isAppOf ``List then mkListLit (mkConst ``Nat) chosen.toList else stateValue result chosen
    return mkApp3 (mkConst ``Except.ok [0, 0]) (mkApp (mkConst ``List [0]) (mkConst ``Nat)) result x

/-- Flatten the parameters and results of a shared helper in the array
    kernel. Read each body once per frame shape, including its checks. -/
partial def acall (name : Name) (us : List Level) (args : Array Expr) : ReadM (Option Expr) := do
  let fail {α : Type} (why : String) : ReadM α :=
    throwError "the reader cannot read a call of {name}, a function kept as one (`plain_fn`): {why}"
  let .defnInfo info ← getConstInfo name | fail "it is no definition"
  let (takes, result) ← forallTelescope info.type fun xs result => do
    let mut takes : Array (Option Expr) := #[]
    for x in xs do
      let type ← headForm (← inferType x)
      if type.isConstOf ``Call then takes := takes.push none
      else takes := takes.push (some type)
    return (takes, ← headForm result)
  let may := result.isAppOfArity ``Except 2
  let resultType ← if may then headForm result.appArg! else pure result
  let rks ← kindsOf resultType
  if args.size < takes.size then return none
  if args.size > takes.size then fail "it is given more than it takes"
  if hasSmartUnfoldingDecl (← getEnv) name then fail "it is defined by recursion"
  let mut given := #[]
  let mut handed : Array Nat := #[]
  for i in [:takes.size] do
    match takes[i]! with
    | none => unless some args[i]! == (← get).call do fail "it is given a call that is not the one the function is given"
    | some type =>
      let fields ← vals type #[] args[i]!
      for v in fields do
        if v.isAppOf ``Val.a then handed := handed.push ((varNo? v.appArg!).getD 0)
      given := given ++ fields
  -- An array that stands and is not given goes through the function all
  -- the same, and comes back as it was: the code keeps what it knows of
  -- a region through a call only so.
  let live := (← get).live
  let omitArrays := adder.scalarFrames.get (← getOptions) || (← get).side || live.any (· ≥ acarriedFrom)
  let through := if omitArrays then #[] else live.filter (!handed.contains ·)
  given := given ++ through.map fun j => valA (varNo j)
  let pks := (← (takes.filterMap id).mapM (fun t => do kindsOf t)).flatten ++ Array.replicate through.size true
  let own := rks
  let rks := rks ++ Array.replicate through.size true
  let f ← match (← get).afns.findIdx? (fun fn => fn.1 == name && fn.2.1.size == pks.size) with
    | some f => pure f
    | none =>
      let outer ← get
      set { outer with caller := name, inputs := #[], items := #[], depth := pks.size, level := 0, side := false, carried := #[], acarried := #[],
                       chosen := #[], stops := none, counts := none, exits := false, indexed := false, live := #[], tables := #[] }
      let mut params := #[]
      let mut j := 0
      for i in [:takes.size] do
        match takes[i]! with
        | none => params := params.push args[i]!
        | some type =>
          let mut fields := #[]
          for array in ← kindsOf type do
            fields := fields.push (← if array then newArr j else newAtom (mkApp (mkConst ``E.var) (mkRawNatLit j)) false)
            j := j + 1
          params := params.push (← stateValue type fields)
      let mut more := #[]
      for _ in [:through.size] do
        more := more.push (← newArr j)
        j := j + 1
      let v ← head #[] (mkAppN (info.value.instantiateLevelParams info.levelParams us) params)
      let v ← if v.hasExprMVar then pure v else headForm v
      if may && !v.isAppOfArity ``Except.ok 3 then fail "its body ends in what it returns: it does not raise"
      let mut outs ← vals resultType #[] (if may then v.appArg! else v)
      for a in more do outs := outs.push (valA (← arrNo #[] a))
      let inner ← get
      let cut ← if adder.projectArrays.get (← getOptions) && !adder.closedFrames.get (← getOptions) then
          projectArrays inner.afns.size pks inner.items outs
        else pure none
      let (fs,body) ← match cut with
        | some (inputs,results,remote,wrapper) =>
          pure (inner.afns.push (name ++ `payload, inputs, results, remote), wrapper)
        | none => pure (inner.afns, ← assembleAp inner.items pks.size (← apRet outs))
      set { outer with atoms := inner.atoms, aatoms := outer.aatoms.fold (fun all m v => all.insert m v) inner.aatoms,
                       later := inner.later, natural := inner.natural,
                       names := inner.names, afns := fs.push (name, pks, rks, body) }
      pure fs.size
  let d := (← get).depth
  modify fun s => { s with items := s.items.push (.acall f given rks d), depth := d + rks.size,
                           live := s.live.filter fun j => !handed.contains j && !through.contains j }
  let mut out := #[]
  for j in [:own.size] do
    out := out.push (← if own[j]! then newArr (d + j) else newAtom (mkApp (mkConst ``E.var) (mkRawNatLit (d + j))) false)
  -- What went through is from here on what came back.
  for i in [:through.size] do
    let (was, now) := (through[i]!, d + own.size + i)
    modify fun s => { s with
      aatoms := s.aatoms.fold (fun all m v => if v == (was, s.level) then all.insert m (now, s.level) else all) s.aatoms,
      live := s.live.push now }
  let resultValue ← stateValue resultType out
  if !may then return some resultValue
  return some (mkApp3 (mkConst ``Except.ok [0, 0]) result.appFn!.appArg! resultType resultValue)

/-- The numbers of a tuple, however many. -/
partial def leaves (e : Expr) : ReadM (List Expr) := do
  let t ← headForm (← inferType e)
  if t.isConstOf ``PUnit then return []
  if t.isConstOf ``Nat then return [(← nat #[] e).1]
  -- A typed word is the number it holds, as `vals` has it.
  if nominal t then
    return [(← nat #[] (mkApp (mkAppN (mkConst (t.getAppFn.constName! ++ `val)) t.getAppArgs) e)).1]
  let (info, v) ← constructed (← head #[] e)
  unless info.name == ``Prod.mk do refuse v "it is not a tuple of numbers"
  return (← nat #[] v.appFn!.appArg!).1 :: (← leaves v.appArg!)

/-- The `k` numbers of a loop's state: a number, or a tuple of them. -/
partial def parts (k : Nat) (env : Array Expr) (e : Expr) : ReadM (Array (Expr × Bool)) := do
  if k == 1 then return #[← nat env e]
  let (info, v) ← constructed (← head env e)
  unless info.name == ``Prod.mk do refuse v "it is not a tuple of numbers"
  return #[← nat #[] v.appFn!.appArg!] ++ (← parts (k - 1) #[] v.appArg!)

/-- `iterate n init step`: a loop of the body. `step` is read once, on a
    state and a number of turns left that stand for themselves, as a body
    of its own; what it takes from outside the loop is listed. With
    `raises`, the type of what a `do` function raises, the loop is a `for`
    over a range as `loopExc` has it: the step ends in `ForInStep.yield`
    of the next state, an `if` in it is a join, and the body is a `Dp`. -/
partial def loop (env : Array Expr) (args : Array Expr) (raises : Option Expr := none) : ReadM Expr := do
  let fail {α : Type} (why : String) : ReadM α := throwError "the reader cannot read a loop: {why}"
  if (← get).level > 0 then fail "it is inside a loop's body: put it in a function the body calls (`plain_fn`)"
  let count := (← nat env args[1]!).1
  -- The state: a number or a tuple of them.
  let k ← size (← headForm (args[0]!.instantiateRev env)) fail
  -- Whether a number is field arithmetic the kernel has a node of.
  let arithmetic (v : Expr × Bool) : ReadM Bool := do
    return v.2 && !isCarried v.1 && !v.1.isAppOf ``E.ite && !(← get).chosen.contains v.1 && v.1 != turnsLeft
  let starts ← parts k env args[2]!
  let startField ← starts.mapM arithmetic
  -- A turn that may break or raise says first whether it breaks.
  let exits := raises.isSome && (← mayLeave (args[3]!.instantiateRev env))
  -- The body, read on its own: the state is its first variables.
  let outer ← get
  set { outer with items := #[], depth := k, level := 1, side := false, carried := #[], chosen := #[], stops := none,
                   counts := if raises.isSome then some count else none, exits := exits }
  let mut state := #[]
  for i in [:k] do state := state.push (← newAtom (mkApp (mkConst ``E.var) (mkRawNatLit i)) true)
  let step := mkApp2 (args[3]!.instantiateRev env) (← newAtom turnsLeft false) (tuple state)
  let mut mark := mkApp (mkConst ``E.num) (mkRawNatLit 0)
  let nexts ← if raises.isSome then do
      -- A turn of a `for` goes on with the next state, or breaks with it.
      let v ← head #[] step
      unless v.isAppOfArity ``Except.ok 3 do
        fail "a turn of a `for` ends in the next state or in `break`: this one raises wherever it goes"
      if v.appArg!.isAppOfArity ``stepOf 3 then
        -- What an `if` whose sides end the turn chose.
        mark := (← nat #[] (v.appArg!.getArg! 1)).1
        parts k #[] (v.appArg!.getArg! 2)
      else
        let (info, next) ← constructed (← head #[] v.appArg!)
        if info.name == ``ForInStep.done then
          unless exits do fail "unexpected break in a non-exiting loop layout"
          mark := mkApp (mkConst ``E.num) (mkRawNatLit 1)
        else unless info.name == ``ForInStep.yield do fail "a turn of a `for` ends in the next state or in `break`"
        parts k #[] next.appArg!
    else parts k #[] step
  let nextField ← nexts.mapM arithmetic
  let inner ← get
  -- A component is kept as a residue where it starts as one and each turn
  -- leaves one: field arithmetic, or a number below the modulus. A turn
  -- that leaves another component as it is leaves what that one is.
  let m := inner.modulus.getD P
  let small (v : Expr × Bool) : Bool := (num? v.1).any (· < m)
  -- And the body reads it only as an operand of field arithmetic: an
  -- argument of a call is a word.
  let read := (inner.items.foldl (fun acc item => match item with
      | .bind value => wordUses value acc
      | .call _ args _ => args.foldl (fun acc a => wordUses a acc) acc
      | .join cnd a b _ => wordUses b (wordUses a (wordUses cnd acc))
      | .nat _ _ a b => wordUses b (wordUses a acc)
      | .throwIf cnd data _ => data.2.foldl (fun a x => wordUses x a) (wordUses cnd acc)
      | _ => acc) #[])
  let read := nexts.foldl (fun acc v => if (var? v.1).isSome then acc else wordUses v.1 acc) read
  -- A state the kernel chooses between, turn by turn, is words.
  let mut residue := (Array.range k).map fun i =>
    !exits && (startField[i]! || small starts[i]!) && (nextField[i]! || small nexts[i]!) && !read.contains i
  for _ in [:k] do
    residue := (Array.range k).map fun i =>
      residue[i]! && ((var? nexts[i]!.1).all fun j => j ≥ k || residue[j]!)
  let kept (v : Expr × Bool) (i : Nat) : ReadM Expr := do
    match num? v.1, residue[i]! with
    | some c, true =>
      modify fun s => { s with residues := s.residues.push c }
      return mkApp (mkConst ``E.felt) v.1
    | _, _ => return v.1
  let mut init := #[]
  let mut next := #[]
  for i in [:k] do
    init := init.push (← kept starts[i]! i)
    next := next.push (← kept nexts[i]! i)
  let inner ← get
  set { outer with atoms := inner.atoms, later := inner.later, modulus := inner.modulus, residues := inner.residues,
                   fns := inner.fns, bodies := inner.bodies, natural := inner.natural }
  -- What the body takes from outside it knows by its residue, unless it
  -- reads it anywhere but as an operand of field arithmetic: then the
  -- kernel carries the word. Those come first.
  let values := next ++ inner.items.flatMap fun
    | .bind value => #[value]
    | .call _ args _ => args
    | .join cnd a b _ => #[cnd, a, b]
    | .nat _ _ a b => #[a, b]
    | .throwIf cnd data _ => #[cnd] ++ data.2.toArray
    | _ => #[]
  let uses := values.foldl (fun acc e => wordUses e acc) #[]
  let asWord (i : Nat) : Bool := uses.contains (carriedFrom + i)
  let order := ((List.range inner.carried.size).filter asWord ++ (List.range inner.carried.size).filter (!asWord ·)).toArray
  let words := (order.filter asWord).size
  -- The body's own variables come after what it takes from outside.
  let renumber (e : Expr) : Expr := e.replace fun x =>
    match var? x with
    | some n =>
      let n := if n ≥ carriedFrom then k + (order.idxOf? (n - carriedFrom)).getD 0
        else if n ≥ k then n + inner.carried.size else n
      some (mkApp (mkConst ``E.var) (mkRawNatLit n))
    | none => none
  -- A variable the kernel keeps as a word is read as a residue where field arithmetic takes it.
  let isWord (n : Nat) : Bool :=
    if n < k then !residue[n]! else n < k + words
  let final (e : Expr) : Expr := reflag isWord (renumber e)
  let mut body := mkApp (mkConst ``Prog.ret) (← mkListLit (mkConst ``E) (next.toList.map final))
  if raises.isSome then
    for item in inner.items do
      if exits && item matches .throwIf .. then continue
      unless item matches .bind _ | .call .. | .join .. | .nat .. do
        fail "a turn of a `for` binds, calls, raises and joins the sides of an `if`: a loop inside it is one in a function it calls, and so is what a function it calls raises"
    body := final (← assembleDp inner.items (if exits then mark :: next.toList else next.toList))
  else for item in inner.items.reverse do
    match item with
    | .bind value => body := mkApp2 (mkConst ``Prog.let_) (final value) body
    | .call idx args results =>
      body := mkApp4 (mkConst ``Prog.call) (mkRawNatLit idx) (← mkListLit (mkConst ``E) (args.toList.map final))
        (mkRawNatLit results) body
    | _ => fail "its body requires, or holds a loop: a loop inside a loop is one in a function the body calls"
  let carried := order.map (inner.carried[·]!)
  let (cw, cr) := (carried.extract 0 words, carried.extract words carried.size)
  modify fun s => { s with
    items := s.items.push (if exits then .fore count init cw cr body
      else if raises.isSome then .forl count init (residue.map (!·)) cw cr body
      else .loop count init (residue.map (!·)) cw cr body),
    depth := s.depth + k }
  let mut ended := #[]
  for i in [:k] do
    ended := ended.push (← newAtom (mkApp (mkConst ``E.var) (mkRawNatLit (outer.depth + i))) residue[i]!)
  -- A `for` gives its state to what follows, as a `do` function does.
  if let some raised := raises then
    return mkApp3 (mkConst ``Except.ok [0, 0]) raised (← headForm (args[0]!.instantiateRev env)) (tuple ended)
  return tuple ended
where
  /-- How many numbers a state of this type is. -/
  size (type : Expr) (fail : String → ReadM Nat) : ReadM Nat := do
    if type.isConstOf ``Nat then return 1
    if let .app (.app (.const ``Prod _) first) rest := type then
      if (← headForm first).isConstOf ``Nat then return 1 + (← size (← headForm rest) fail)
    fail "its state is neither a number nor a tuple of numbers"

/-- The parts of a hash: of each, the word as an `E`, and its first byte
    and how many, which are numbers known as the function is read. -/
partial def hashParts (v : Expr) : ReadM (List (Expr × Nat × Nat)) := do
  let (info, v) ← constructed v
  if info.name == ``List.nil then return []
  unless info.name == ``List.cons do refuse v "it is not a list of the parts of a hash"
  let (_, part) ← constructed (← head #[] v.appFn!.appArg!)
  let (word, _) ← nat #[] part.appFn!.appArg!
  let (_, cut) ← constructed (← head #[] part.appArg!)
  let (start, _) ← nat #[] cut.appFn!.appArg!
  let (len, _) ← nat #[] cut.appArg!
  let (some start, some len) := (num? start, num? len)
    | refuse part "which bytes of a word a hash takes is not known as the function is read"
  if start + len > 32 then refuse part "a word has 32 bytes"
  return (word, start, len) :: (← hashParts (← head #[] v.appArg!))

partial def preInput (cd : Expr) (raw : Option Expr) (a : Array Expr) : ReadM (Bool × List Expr) := do
  let some bs := raw | do
    let size := mkApp (mkConst ``E.num) (mkRawNatLit 32)
    return (false, [size,size,size,(← nat #[] a[1]!).1,(← nat #[] a[2]!).1,(← nat #[] a[3]!).1])
  if bs.isAppOfArity ``dataBytes 3 || bs.isAppOfArity ``bytesAt 3 then
    let src := if bs.isAppOf ``dataBytes then cd else mkApp (mkConst ``Call.data) cd
    unless ← sameTerm (bs.getArg! 0) src do refuse bs "expected this call's data"
    return (true, [(← nat #[] (bs.getArg! 1)).1,(← nat #[] bs.appArg!).1])
  if bs.isAppOfArity ``wordBytes 1 then return (false, [(← nat #[] bs.appArg!).1])
  if bs.isAppOfArity ``List.flatMap 4 && (bs.getArg! 2).isConstOf ``wordBytes then
    return (false, ← items bs.appArg!)
  refuse bs "expected calldata, wordBytes, or a list of words flatMapped with wordBytes"

/-- The numbers of a list, each as an `E`. -/
partial def items (v : Expr) : ReadM (List Expr) := do
  let (info, v) ← constructed v
  if info.name == ``List.nil then return []
  unless info.name == ``List.cons do refuse v "it is not a list of numbers"
  let (item, _) ← nat #[] v.appFn!.appArg!
  return item :: (← items (← head #[] v.appArg!))

end

end Adder.Read
