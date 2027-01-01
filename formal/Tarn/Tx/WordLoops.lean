/- Read word-valued natural-number states without assuming all naturals are
   words. Encode the states at every actual edge, with a proof of decoding. -/
import Tarn.Surface.Read.Base
import Tarn.Tx.WordState
import Tarn.Tx.PureLift
import Tarn.Tx.SignedLink

namespace Tarn.Tx.FromPure
open Lean Meta Surface

private def proj (v : Expr) (i : Nat) :=
  if v.isAppOfArity ``Prod.mk 4 then v.getArg! (i+2) else Expr.proj ``Prod i v

private partial def unpair (x : Expr) (env? : Option Environment := none) : Expr := Id.run do
  let x := x.consumeMData
  let some (v,i) := (match x with
    | .proj ``Prod i v => some (v,i)
    | _ => if x.isAppOfArity ``Prod.fst 3 then some (x.appArg!,0) else
      if x.isAppOfArity ``Prod.snd 3 then some (x.appArg!,1) else none) | return x
  let mut y := unpair v env?
  -- Keep the application in the graph. Only its range proof needs
  -- the actual component of a tuple-valued word procedure.
  if let some env := env? then
    if let some n := y.getAppFn.constName? then
      if (Read.wordBodies.getState env).contains n then
        if let some f := env.find? n then y := f.value!.beta y.getAppArgs
  return if y.isAppOfArity ``Prod.mk 4 then unpair (proj y i) env? else x

private def tableRead (v : Expr) : Bool :=
  ((v.isAppOfArity ``StdDo.uncheckedRead 4 && (v.getArg! 0).isConstOf ``Nat) ||
    (v.isAppOfArity ``getElem! 8 && v.getArg! 0 == mkApp (mkConst ``Array [0]) (mkConst ``Nat))) &&
    !v.appFn!.appArg!.hasFVar

private theorem chooseBound (c a b : Nat) (ha : a < W) (hb : b < W) :
    choose c a b < W := by
  unfold choose
  split <;> assumption

partial def wordBound (v : Expr) : MetaM Expr := do
  let v := unpair v (some (← getEnv))
  if v.isAppOfArity ``Link.held 4 then
    return mkApp (mkAppN (mkConst ``Link.held_lt) v.getAppArgs) (← wordBound v.appArg!)
  if let some n := v.getAppFn.constName? then
    -- Only unfold a named procedure to construct its range proof.
    -- Its application stays intact in the loop and in the source graph.
    if (Read.wordBodies.getState (← getEnv)).contains n then
      return ← wordBound ((← getConstInfo n).value!.beta v.getAppArgs)
    if let some p ← getProjectionFnInfo? n then
      if v.getAppNumArgs == p.numParams + 1 && v.appArg!.isAppOf p.ctorName then
        return ← wordBound (v.appArg!.getArg! (p.numParams + p.i))
  if v.isProj then
    if let some x ← reduceProj? v then return ← wordBound x
  if v.isAppOfArity ``Word256.val 2 then return mkApp2 (mkConst ``Word256.bound) v.appFn!.appArg! v.appArg!
  if v.isAppOfArity ``choose 3 then
    return mkApp5 (mkConst ``chooseBound) (v.getArg! 0) (v.getArg! 1) v.appArg!
      (← wordBound (v.getArg! 1)) (← wordBound v.appArg!)
  let limit ← mkLt v (mkConst ``W)
  if !v.hasFVar && !v.hasMVar && (v.find? tableRead).isNone then
    if (← whnfD (← mkDecide limit)).isConstOf ``true then return ← mkDecideProof limit
  if tableRead v then
    let small := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``true)
    return mkApp3 (mkConst ``table_lt) v.appFn!.appArg! v.appArg! small
  if v.isAppOfArity ``ByteSwap.reverse32 1 then return mkApp (mkConst ``reverse32_lt) v.appArg!
  if v.isAppOfArity ``ByteSwap.reverse64 1 then return mkApp (mkConst ``reverse64_lt) v.appArg!
  if v.isAppOfArity ``ByteSwap.reverse128 1 then return mkApp (mkConst ``reverse128_lt) v.appArg!
  if v.isAppOfArity ``ByteSwap.reverse256 1 then return mkApp (mkConst ``reverse_lt) v.appArg!
  if v.isAppOfArity ``MulMod.mulmod 5 then
    let a := mkApp3 (mkConst ``wmulmod) (v.getArg! 2) (v.getArg! 3) v.appArg!
    if ← withTransparency .all (isDefEqGuarded v a) then return ← wordBound a
  if v.isAppOfArity ``wmulmod 3 then
    return mkAppN (mkConst ``mulmod_lt) (v.getAppArgs.push (← wordBound v.appArg!))
  if v.isAppOfArity ``wiszero 1 then return mkApp (mkConst ``Link.zero_lt) v.appArg!
  if v.isAppOfArity ``weq 2 then return mkAppN (mkConst ``Link.eq_lt) v.getAppArgs
  if v.isAppOfArity ``wlt 2 then return mkAppN (mkConst ``Link.lt_lt) v.getAppArgs
  if v.isAppOfArity ``wbyte 2 then return mkAppN (mkConst ``byte_lt) v.getAppArgs
  if v.getAppNumArgs ≥ 2 then
    let x := v.appFn!.appArg!
    let y := v.appArg!
    for (c,f) in [(``wadd,``Link.add_lt),(``wsub,``Link.sub_lt),(``wmul,``Link.mul_lt),(``wmod,``mod_lt),
        (``wshl,``shl_lt),(``wxor,``Link.xor_lt),(``wor,``or_lt),(``wand,``and_lt),(``wshr,``shr_lt)] do
      let (a,b) := if (c == ``wshl || c == ``wshr) && !v.isAppOf c then (y,x) else (x,y)
      if ← isDefEqGuarded v (mkApp2 (mkConst c) a b) then
        let h := mkApp2 (mkConst f) a b
        if c == ``wand then
          if let some hb ← observing? (wordBound b) then return mkApp h hb
          return mkApp3 (mkConst ``and_left_lt) a b (← wordBound a)
        if c == ``wmod || c == ``wshr then return mkApp h (← wordBound b)
        if c == ``wxor || c == ``wor then return mkApp2 h (← wordBound a) (← wordBound b)
        return h
  throwError "a loop needs a bound below 2^256 for {v}"

/-- Normalize unit ranges with a nonzero lower bound before selecting the
    ordinary or early-exit continuation. -/
def shiftedRange (e : Expr) : MetaM (Option Simp.Result) := do
  unless e.isAppOfArity ``ForIn.forIn 8 && (e.getArg! 0).isConstOf ``Tx do return none
  let #[_,_,_,_,state,r,init,f] := e.getAppArgs | return none
  unless r.isAppOfArity ``Std.Legacy.Range.mk 4 && (r.getArg! 0).nat? != some 0 &&
    (r.getArg! 2).nat? == some 1 do return none
  let some small ← observing? (wordBound (r.getArg! 1)) | return none
  let h := mkAppN (mkConst ``offsetRange) #[state,r.getArg! 0,r.getArg! 1,r.appArg!,init,f,small]
  let some (_,_,rhs) := (← inferType h).eq? | throwError "expected a range equation"
  return some {expr := rhs,proof? := some h}

private def word (v : Expr) : MetaM Expr := do
  if v.isAppOfArity ``Word256.val 2 && v.appFn!.appArg!.isConstOf ``Domain.uint then return v.appArg!
  return mkApp3 (mkConst ``Word256.mk) (mkConst ``Domain.uint) v (← wordBound v)

def isCells (t : Expr) := t.isAppOfArity ``Array 1 && t.appArg!.isConstOf ``Nat

/-- Classify the source parameter before replacing arrays with bounded
    words. Only types are reduced, never the held argument itself. -/
def parameterType (t : Expr) : MetaM Expr := do
  let t ← whnfD t
  if t.isAppOfArity ``Array 1 then return mkApp t.appFn! (← whnfD t.appArg!)
  return t

/-- A flat record of natural-number lanes is carried as a product of
    bounded words. Parameterized or dependent records are left alone. -/
private def lanes? (env : Environment) (t : Expr) : Option (Name × Nat) := do
  let .const name [] := t | none
  let some info := getStructureInfo? env name | none
  let some (.inductInfo i) := env.find? name | none
  _root_.guard (i.numParams == 0 && !info.fieldNames.isEmpty)
  let [ctor] := i.ctors | none
  let some (.ctorInfo c) := env.find? ctor | none
  let mut ty := c.type
  for _ in info.fieldNames do
    _root_.guard (ty.isForall && ty.bindingDomain!.isConstOf ``Nat)
    ty := ty.bindingBody!
  _root_.guard (ty == t)
  return (ctor,info.fieldNames.size)

private def laneType (n : Nat) : Expr := Id.run do
  let mut t := mkConst ``U256
  for _ in [1:n] do t := mkApp2 (mkConst ``Prod [0,0]) (mkConst ``U256) t
  return t

private partial def stateType (env : Environment) (t : Expr) : Expr :=
  if t.isConstOf ``Nat then mkConst ``U256
  else if isCells t then mkApp (mkConst ``Array [0]) (mkConst ``U256)
  else if t.isAppOfArity ``Prod 2 then mkApp2 t.getAppFn (stateType env t.appFn!.appArg!) (stateType env t.appArg!)
  else if let some (_,n) := lanes? env t then laneType n
  else t

private partial def decode (env : Environment) (t v : Expr) : Expr := Id.run do
  if t.isConstOf ``Nat then return mkApp2 (mkConst ``Word256.val) (mkConst ``Domain.uint) v
  if isCells t then return mkApp (mkConst ``values) v
  if t.isAppOfArity ``Prod 2 then
    let a := t.appFn!.appArg!
    let b := t.appArg!
    return mkApp4 (mkConst ``Prod.mk [0,0]) a b (decode env a (proj v 0)) (decode env b (proj v 1))
  if let some (ctor,n) := lanes? env t then
    let mut x := v
    let mut r := mkConst ctor
    for j in [0:n] do
      r := mkApp r (decode env (mkConst ``Nat) (if j+1 == n then x else proj x 0))
      x := proj x 1
    return r
  return v

private partial def encode (t v : Expr) : MetaM (Expr × Expr) := do
  let env ← getEnv
  let v := unpair v
  if let some (ctor,n) := lanes? env t then
    let field (j : Nat) := if v.isAppOfArity ctor n then v.getArg! j else Expr.proj t.constName! j v
    let mut x ← word (field (n-1))
    for j in (List.range (n-1)).reverse do
      x := mkApp4 (mkConst ``Prod.mk [0,0]) (mkConst ``U256) (laneType (n-1-j)) (← word (field j)) x
    return (x,← mkEqRefl v)
  if t.isConstOf ``Nat then return (← word v, ← mkEqRefl v)
  if t.isAppOfArity ``Prod 2 then
    let a := t.appFn!.appArg!
    let b := t.appArg!
    let (x,y) := (proj v 0,proj v 1)
    let (l,h) ← encode a x
    let (r,g) ← encode b y
    return (mkApp4 (mkConst ``Prod.mk [0,0]) (stateType env a) (stateType env b) l r,
      ← mkAppM ``pair #[decode env a l,x,decode env b r,y,h,g])
  if isCells t then
    -- Typed helpers may already have converted the table at the
    -- call boundary. Both views decode the same bounded words.
    if v.isAppOfArity ``values 1 || v.isAppOfArity ``Link.asNats 1 then
      return (v.appArg!,← mkEqRefl v)
    if v.isAppOfArity ``Array.replicate 3 then
      let w ← word v.appArg!
      let n := v.appFn!.appArg!
      return (← mkAppM ``Array.replicate #[n,w],mkApp2 (mkConst ``replicated) n w)
    if v.isAppOfArity ``Array.set! 4 then
      let xs := v.getArg! 1
      let i := v.getArg! 2
      let (a,h) ← encode t xs
      let w ← word v.appArg!
      return (← mkAppM ``Array.set! #[a,i,w],mkApp5 (mkConst ``set) a xs i w h)
    if let some r ← withTransparency .all (unfoldDefinition? v.consumeMData) then
      let a := r.headBeta.consumeMData
      if a.isAppOf ``Array.replicate || a.isAppOf ``Array.set! then return ← encode t a
    throwError "unknown array state at a loop edge: {v}"
  return (v,← mkEqRefl v)

private structure Edge where
  state : Expr
  get : Expr
  k : Expr
  target : Expr
  via : Expr

/-- Replaying set! to compute the size of a buffer unfolds every earlier
    bounds check. Strip the writes once and lift the size proof back. -/
private partial def laneFits? (xs i : Expr) : MetaM (Option Expr) := do
  if xs.isAppOfArity ``Array.set! 4 then
    let a := xs.getArg! 1
    let some h ← laneFits? a i | return none
    return some (mkApp5 (mkConst ``laneFits) a i (xs.getArg! 2) xs.appArg! h)
  unless xs.isAppOf ``Array.replicate || !xs.hasFVar do return none
  let h ← mkLt i (← mkAppM ``Array.size #[xs])
  unless (← whnfD (← mkDecide h)).isConstOf ``true do return none
  return some (← mkDecideProof h)

/-- Forward a constant lane from a freshly populated buffer before
    encoding loop edges. A write at the read index needs a size proof
    since an out-of-range set! leaves the array unchanged. -/
private def forwardLane (e : Expr) : MetaM (Option Simp.Result) := do
  unless e.isAppOfArity ``StdDo.uncheckedRead 4 || e.isAppOfArity ``getElem! 8 do return none
  let a := e.appFn!.appArg!
  unless a.isAppOfArity ``Array.set! 4 && (a.getArg! 0).isConstOf ``Nat do return none
  let #[_,xs,i,x] := a.getAppArgs | return none
  let j := e.appArg!
  if i.hasFVar || j.hasFVar then return none
  let some m ← getNatValue? (← whnfD i) | return none
  let some n ← getNatValue? (← whnfD j) | return none
  if m == n then
    let some h ← laneFits? xs i | return none
    return some {expr := x, proof? := some (mkApp4 (mkConst ``readSet) xs i x h)}
  let h := mkApp5 (mkConst ``readOther) xs i x j (← mkDecideProof (mkNot (← mkEq i j)))
  let some (_,_,rhs) := (← inferType h).eq? | return none
  return some {expr := rhs,proof? := some h}

/-- Work accumulated since the last checked loop equation. Charge only
    the local turn, never the remaining program under its continuation.
    A small number of large turns and a long chain of tiny ones both
    need boundaries. Shared arithmetic is counted once per turn. -/
private structure Pending where
  turns : Nat := 0
  nodes : Nat := 0

private def Pending.cut (pending : IO.Ref Pending) (body : Expr) : MetaM Bool := do
  let prev ← pending.get
  let turns := prev.turns + 1
  let nodes := prev.nodes + (← (ShareCommon.shareCommon' body).numObjs)
  let full := turns ≥ 8 || nodes ≥ 8192
  pending.set (if full then {} else ⟨turns,nodes⟩)
  return full

/-- Give each scalar an explicit pure binding before beta reduction.
    The body sees a variable even in passes that use kernel reduction.
    Site numbers are local to this definition until the exporter opens
    nested definitions in the caller's numbering. -/
def holdArguments (space : Name) (site : Nat) (args : Array Expr) (f : ConstantInfo) :
    MetaM Simp.Result := do
  let env ← getEnv
  let some id := env.find? (space ++ `heldId) | return {expr := f.value!.beta args}
  let mask := (← getConstInfo (space ++ `heldMask)).value!.rawNatLit?.getD 0
  if mask == 0 then return {expr := f.value!.beta args}
  -- Align the actuals while the head is still folded. In particular
  -- the kernel need not compare two expanded chains of Tx actions.
  let mut aligned ← mkEqRefl (mkConst f.name)
  let mut slots := #[]
  let mut inputs := #[]
  let mut t := f.type
  let uint := mkConst ``Domain.uint
  for x in args, j in [:args.size] do
    t := t.bindingBody!
    if !mask.testBit j || t.hasLooseBVar 0 then
      aligned ← mkCongrFun aligned x
      continue
    slots := slots.push j
    -- Ordinal zero starts a new site in the exporter, even when
    -- the first source scalar was specialized as a selector.
    let params := #[id.value!,mkRawNatLit site,mkRawNatLit inputs.size,x]
    let a := mkAppN (mkConst ``Link.held) params
    -- A direct write may need a bound that is unavailable during
    -- symbolic linking. Preserve the original natural in that case.
    if let some bound ← observing? (wordBound a) then
      inputs := inputs.push (mkConst ``U256,mkApp3 (mkConst ``Word256.mk) uint a bound)
      aligned ← mkCongr aligned (← mkEqSymm (mkAppN (mkConst ``Link.held_val) (params.push bound)))
    else
      inputs := inputs.push (mkConst ``Nat,a)
      aligned ← mkCongr aligned (← mkEqSymm (mkAppN (mkConst ``Link.held_eq) params))
  withLocalDeclsDND (inputs.map fun (t,_) => (`parameter,t)) fun xs => do
    let mut actual := args
    for j in slots, x in xs, (t,_) in inputs do
      let y := if t.isConstOf ``Nat then x else mkApp2 (mkConst ``Word256.val) uint x
      actual := actual.set! j y
    let mut result := f.value!.beta actual
    let mut proof := aligned
    let values := inputs.map Prod.snd
    for i in (List.range slots.size).reverse do
      let (t,a) := inputs[i]!
      let k ← mkLambdaFVars #[xs[i]!] result
      let law ← mkAppM ``Link.parameter_bind #[a,k]
      proof ← mkEqTrans proof (← mkEqSymm (law.replaceFVars xs values))
      result ← mkAppM ``Bind.bind #[mkApp2 (mkConst ``Link.parameter) t a,k]
    return {expr := result, proof? := some proof}

/-- Preserve the caller's table as an array of bounded words. The
    typed equation applies before lowering the continuation, including
    calls reached through the result of a preceding loop. -/
private def arrayCall (site : Nat) (e : Expr) : MetaM (Option Simp.Result) := do
  let some (.str n "continuation") := e.getAppFn.constName? | return none
  let env ← getEnv
  let some linked := env.find? (n ++ `words_eq) | return none
  unless e.getAppNumArgs == linked.type.getNumHeadForalls do return none
  let some f := env.find? (n ++ `words) | return none
  let mut t := f.type
  let mut args := #[]
  let mut aligned ← mkEqRefl e.getAppFn
  for x in e.getAppArgs do
    let domain := t.bindingDomain!
    if domain.isAppOfArity ``Array 1 && domain.appArg!.isConstOf ``U256 then
      let some (b,h) ← observing? (encode (← parameterType (← inferType x)) x) | return none
      aligned ← mkCongr aligned (← mkEqSymm h)
      args := args.push b
    else
      aligned ← mkCongrFun aligned x
      args := args.push x
    t := t.bindingBody!
  let h ← mkEqTrans aligned (mkAppN (mkConst linked.name) args)
  return some (← Simp.mkEqTransOptProofResult (some h) true (← holdArguments n site args f))

private theorem sameWord (x y : Nat) (a : x < W) (b : y < W) (eq : x = y) :
    (⟨x,a⟩ : U256) = ⟨y,b⟩ := by subst y; rfl

private theorem parameterWord {β : Type} (x y : Nat) (h : x = y) (b : y < W) (k : Nat → Tx β) :
    (Link.parameter x >>= k) = (@Link.parameter U256 ⟨y,b⟩ >>= fun v => k v.val) := by
  rw [Link.parameter_bind, Link.parameter_bind, h]

private partial def lower (check : Expr → MetaM Expr) (pending : IO.Ref Pending) (ctx : Simp.Context) (edges : Array Edge) (source : Expr) : MetaM Simp.Result := do
  let base := Simp.mkDefaultMethodsCore #[]
  let pre (e : Expr) : Simp.SimpM Simp.Step := do
    if let some (.str n "continuation") := e.getAppFn.constName? then
      if let some r ← arrayCall (← getThe Simp.State).numSteps e then return .visit r
      if (← getEnv).contains (n ++ `handoff) then
        let f ← getConstInfo (n ++ `continuation)
        if e.getAppNumArgs == f.type.getNumHeadForalls then
          return .visit (← holdArguments n (← getThe Simp.State).numSteps e.getAppArgs f)
        if let some body ← delta? e then return .visit {expr := body}
    -- A held argument may read the caller's array before its elements
    -- have been encoded. Once the read lowers to a word, expose its
    -- bound to the continuation before visiting the child's loop.
    if e.isAppOfArity ``Bind.bind 6 then
      let p := e.getArg! 4
      if p.isAppOfArity ``Link.parameter 2 && p.appArg!.isAppOfArity ``Link.held 4 then
        let r ← lower check pending ctx #[] p.appArg!
        if let some b ← (observing? (wordBound r.expr) : MetaM (Option Expr)) then
          let h := mkApp6 (mkConst ``parameterWord) (e.getArg! 3) p.appArg! r.expr (← r.getProof) b e.appArg!
          return .visit {expr := (← inferType h).appArg!,proof? := some h}
    -- Rebuild dependent bounds at the new value. Transporting the old
    -- proof along a table read would retain that read after the memory
    -- pass replaces its result by a fresh variable.
    if e.isAppOfArity ``Word256.mk 3 && (e.getArg! 0).isConstOf ``Domain.uint then
      let x := e.getArg! 1
      let r ← lower check pending ctx #[] x
      if r.expr == x then return .done {expr := e}
      let h ← wordBound r.expr
      let y := mkApp3 (mkConst ``Word256.mk) (mkConst ``Domain.uint) r.expr h
      return .done {expr := y,proof? := some (mkApp5 (mkConst ``sameWord) x r.expr e.appArg! h (← r.getProof))}
    -- A closed selector can discard a whole ROM read. Do this before
    -- binding either arm to a memory operation, including in a loop.
    if e.isAppOfArity ``Tarn.choose 3 then
      let test := e.getArg! 0
      unless test.hasFVar || test.hasMVar do
        if let some n ← getNatValue? (← whnfD test) then
          return .visit {expr := if n == 0 then e.appArg! else e.getArg! 1}
    if let some r ← forwardLane e then return .visit r
    let breaks := e.isAppOfArity ``Link.filled 5
    unless breaks || e.isAppOfArity ``Link.loop 5 do return ← base.pre e
    let #[state,n,init,turn,rest] := e.getAppArgs | return .continue
    let env ← getEnv
    let typed := stateType env state
    if typed == state then return .continue
    let init' ← lower check pending ctx #[] init
    let (b,h) ← encode state init'.expr
    let h ← mkEqTrans h (← mkEqSymm (← init'.getProof))
    let get ← withLocalDeclD `x typed fun x => mkLambdaFVars #[x] (decode env state x)
    let (body,step) ← withLocalDeclD `i (mkConst ``Nat) fun i => withLocalDeclD `a typed fun a => do
      let tail ← mkArrow (mkConst ``Own) (mkConst ``Run)
      let ks := Array.replicate (if breaks then 2 else 1) (`k,← mkArrow state tail)
      let targets := Array.replicate ks.size (`next,← mkArrow typed tail)
      withLocalDeclsDND ks fun old => withLocalDeclsDND targets fun fresh => do
        let more ← old.zipWithM (fun k target => do
          let via ← mkAppM ``Link.via #[get,k]
          pure ({state,get,k,target,via} : Edge)) fresh
        let r ← lower check pending ctx more (turn.beta (#[i,decode env state a] ++ old))
        let rhs := r.expr.replace fun z => (more.find? (·.via == z)).map (·.target)
        -- Arithmetic may share the same product through many projections.
        -- Visit each subterm once when testing for an escaping continuation.
        let free := (collectFVars {} rhs).fvarSet
        if old.any (free.contains ·.fvarId!) then throwError "a loop continuation escapes a turn"
        return (← mkLambdaFVars (#[i,a] ++ fresh) rhs,← mkLambdaFVars (#[i,a] ++ old) (← r.getProof))
    -- Check the local turn before lowering its continuation. Hoisting
    -- the whole equality would duplicate the rest of the program in
    -- every preceding theorem.
    let step ← check step
    let proof ← mkAppM (if breaks then ``filled_eq else ``loop_eq) #[get,n,init,b,turn,body,rest,h,step]
    let some (_,_,rhs) := (← inferType proof).eq? | throwError "expected a loop equation"
    -- The initial state and body already have their own equality proofs.
    -- Lower the count separately since it can read a live array. Only
    -- the continuation sees the new decoded argument. Revisiting the
    -- full right side duplicates every nested turn under fresh binders.
    Meta.resetCache
    let after ← lower check pending ctx edges rhs.appArg!
    let count ← lower check pending ctx #[] n
    let fn := mkApp rhs.getAppFn typed
    let joined ← if count.expr == n then mkCongrArg rhs.appFn! (← after.getProof) else do
      let same ← mkCongrArg fn (← count.getProof)
      mkCongr (← mkCongrFun (← mkCongrFun same b) body) (← after.getProof)
    let eq ← mkEqTrans proof joined
    let eq ← if ← Pending.cut pending body then do
        Meta.resetCache
        check eq
      else pure eq
    return .done {expr := mkApp4 fn count.expr b body after.expr,proof? := some eq}
  let post (e : Expr) : Simp.SimpM Simp.Step := do
    -- A named initializer can be written and then read by a scalar turn
    -- before the first loop carrying the array. Encode that first write
    -- as well so the memory pass only ever stores bounded words.
    if e.isAppOfArity ``Array.set! 4 && (e.getArg! 0).isConstOf ``Nat then
      let a := unpair (e.getArg! 1)
      if a.isAppOfArity ``values 1 || !a.hasFVar then
        let (xs,h) ← encode (mkApp (mkConst ``Array [0]) (mkConst ``Nat)) e
        return .done {expr := mkApp (mkConst ``values) xs,proof? := some (← mkEqSymm h)}
    if e.isAppOfArity ``Link.leave 3 then
      if let some edge := edges.find? (·.k == e.appFn!.appArg!) then
        let (b,h) ← encode edge.state e.appArg!
        let proof ← mkAppM ``leave_eq #[edge.get,edge.k,e.appArg!,b,h]
        let some (_,_,rhs) := (← inferType proof).eq? | throwError "expected a loop edge equation"
        return .done {expr := rhs,proof? := some proof}
    base.post e
  return (← Simp.main source ctx (methods := {base with pre, post})).1

def wordLoops (e : Expr) (check : Expr → MetaM Expr := pure) : MetaM Simp.Result := do
  let rules ← (← ({} : SimpTheorems).addConst ``get).addConst ``getValue
  lower check (← IO.mkRef {}) (← Simp.mkContext {maxSteps := 1000000, singlePass := true, implicitDefEqProofs := false} (simpTheorems := #[rules])) #[] e

private def resultOf (proof : Expr) : MetaM Simp.Result := do
  let some (_,_,rhs) := (← inferType proof).eq? | throwError "expected a word operation equation"
  return {expr := rhs.headBeta,proof? := some proof}

/-- A word taken from a mutable table or carried by a previous turn
    does not have the static bound of a range index. -/
private abbrev Ranges := List (Expr × Nat)

private def indirect (ranges : Ranges) (i : Expr) : Bool :=
  (i.find? fun t => t.isAppOfArity ``Word256.val 2 || t.isAppOfArity ``getElem! 8 ||
    (t.isFVar && (ranges.lookup t).isSome)).isSome

/-- Array lengths and table read bounds are exclusive. Only held
    literals supply exact scalar values inside their continuation. -/
private structure Extents where
  limits : List (Expr × Nat) := []
  literals : List (Expr × Nat) := []

/-- Evaluate small concrete trip counts without mistaking an upper
    estimate (such as the range of a remainder) for an exact value. -/
private def literalCount (sizes : Extents) : Nat → Expr → Option Nat
  | 0, _ => none
  | fuel+1, v => do
    let v := v.consumeMData
    if let some n := v.nat? then return n
    if v.isAppOfArity ``Word256.val 2 then sizes.literals.lookup v
    else
      _root_.guard (v.isAppOfArity ``wmul 2 || v.isAppOfArity ``wadd 2 || v.isAppOfArity ``wsub 2)
      let x ← literalCount sizes fuel (v.getArg! 0)
      let y ← literalCount sizes fuel v.appArg!
      if v.isAppOf ``wmul then return wmul x y
      if v.isAppOf ``wadd then return wadd x y
      _root_.guard (y ≤ x && x < W)
      return x - y

/-- Include the default zero. Only closed tables with numeric entries
    supply a bound, just as for the reader's table instruction. -/
private partial def tableHigh (xs : Expr) (high : Nat := 0) : MetaM (Option Nat) := do
  let xs ← withTransparency .all (whnf xs)
  if xs.isAppOf ``List.nil then return some high
  unless xs.isAppOfArity ``List.cons 3 do return none
  let some n := (← withTransparency .all (whnf xs.appFn!.appArg!)).rawNatLit? | return none
  tableHigh xs.appArg! (max high n)

/-- A cheap proposal for the inclusive upper endpoint. The memory checker
    still establishes every direct access independently. Stop at unknown
    arithmetic rather than normalizing an entire word computation. -/
private def indexHigh (env : Environment) (sizes : Extents) (fuel : Nat) (v : Expr) : Nat :=
  match fuel with
  | 0 => W-1
  | fuel+1 => Id.run do
    let v := v.consumeMData
    if let some n := v.nat? then return n
    if v.isAppOfArity ``Word256.val 2 then
      if let some n := sizes.literals.lookup v then return n
      return (sizes.limits.lookup v).getD W - 1
    let high := indexHigh env sizes fuel
    if let some name := v.getAppFn.constName? then
      if (Read.wordBodies.getState env).contains name then
        if let some f := env.find? name then return high (f.value!.beta v.getAppArgs)
    unless v.getAppNumArgs == 2 do return W-1
    let x := v.appFn!.appArg!
    let y := v.appArg!
    if v.isAppOf ``wand then return min (high x) (high y)
    if v.isAppOf ``wshr then return (W-1) >>> min 256 (x.nat?.getD 0)
    if v.isAppOf ``wmod then return y.nat?.getD W - 1
    if v.isAppOf ``wadd then return min (W-1) (high x + high y)
    if v.isAppOf ``wmul then return min (W-1) (high x * high y)
    return W-1

private def extent (sizes : Extents) (a : Expr) : MetaM (Option Nat) := do
  if a.isAppOfArity ``Array.replicate 3 then
    let n := a.getArg! 1
    if !n.hasFVar && !n.hasLooseBVars then return ← getNatValue? (← whnfD n)
  return sizes.limits.lookup a

private partial def carrySizes (buffered : Bool) (sizes : Extents) (init next : Expr) : MetaM Extents := do
  -- A held literal remains a parameter in the graph. Its exact value
  -- is available only within the continuation of this particular bind.
  if init.isAppOfArity ``Link.parameter 2 then
    let x := init.appArg!
    if x.isAppOfArity ``Word256.mk 3 && (x.getArg! 1).isAppOfArity ``Link.held 4 then
      if let some n := (x.getArg! 1).appArg!.consumeMData.nat? then
        let v := mkApp2 (mkConst ``Word256.val) (mkConst ``Domain.uint) next
        return {sizes with literals := (v,n) :: sizes.literals}
    return sizes
  if init.isAppOfArity ``tableWord 2 then
    -- Extents survive the last access. Only a turn with a live array
    -- keeps Buffer.readFacts throughout the continuation.
    if !buffered then return sizes
    let xs := init.getArg! 0
    if xs.hasFVar || xs.hasMVar || xs.hasLooseBVars then return sizes
    let some n ← tableHigh xs | return sizes
    let v := mkApp2 (mkConst ``Word256.val) (mkConst ``Domain.uint) next
    return {sizes with limits := (v,n+1) :: sizes.limits}
  if init.isAppOfArity ``Prod.mk 4 then
    let sizes ← carrySizes buffered sizes (proj init 0) (proj next 0)
    return ← carrySizes buffered sizes (proj init 1) (proj next 1)
  if let some n ← extent sizes init then return {sizes with limits := (next,n) :: sizes.limits}
  return sizes

/-- Scalar substitution has already erased the let that named the read.
    Recover its outer scope for a straight-line turn indexed by an enclosing
    range variable. Never pull a branch, a mutable buffer or a turn-local
    index across the head. A zero-trip loop still pays for this read. -/
private def outerRead (e : Expr) : Option Expr := do
  _root_.guard (e.isAppOfArity ``Link.loop 5)
  let mut turn := e.getArg! 3
  for _ in [:3] do
    _root_.guard turn.isLambda
    turn := turn.bindingBody!
  _root_.guard (turn.isAppOfArity ``Link.leave 3 && (turn.find? (·.isAppOf ``_root_.ite)).isNone)
  turn.find? fun z => tableRead z && !z.hasLooseBVars && z.appArg!.isFVar

/-- Ordinary Flow has neither the buffer's loop-index fact nor its
    table-result facts. Bound the selected index explicitly. The two
    occurrences of n can be distinct graph nodes, so Bounds.select
    cannot always recognize the clamp as a minimum. -/
private theorem flowLiteral (a : Array Nat) (i n : Nat) (len : a.toList.length = n)
    (small : a.toList.all (Nat.blt · W) = true) (k : U256 → Link.Entry) :
    k ⟨StdDo.uncheckedRead a i, table_lt a i small⟩ =
      (tableWord (a.toList ++ [0]) (choose (wlt i n) (wmod i n) n) >>= k) := by
  refine (guardedLiteral a i n len small k).trans ?_
  by_cases h : i < n
  · rw [wmod, ite_eq_right (Nat.ne_of_gt (Nat.zero_lt_of_lt h)), Nat.mod_eq_of_lt h]
  · rw [wlt, ite_eq_right h]
    rfl

/-- Bind all the reads of the old version before the first destructive write.
    Equal reads in the same expression share their bound variable. -/
private def access (ranges : Ranges) (buffered : Bool) (sizes : Extents) (below : List Expr) (e : Expr) : MetaM (Option Simp.Result) := do
  let loop := e.isAppOfArity ``Link.loop 5 || e.isAppOfArity ``Link.filled 5
  let use ← if loop then pure e.appFn!.appFn! else if e.isAppOfArity ``Link.leave 3 then pure e.appArg!
    else if e.isAppOfArity ``_root_.ite 5 && (e.getArg! 0).isAppOf ``Tx then pure (e.getArg! 1)
    else if e.isAppOfArity ``Pure.pure 4 then pure e.appArg!
    else if e.isAppOfArity ``Bind.bind 6 && (e.getArg! 0).isConstOf ``Tx then pure (e.getArg! 4)
    else return none
  unless ← isDefEq (← inferType e) (mkConst ``Link.Entry) do return none
  -- Only Buffer carries the loop test as a bound on the bare index.
  -- Ordinary Flow and derived indices need independent bounds.
  let high (i : Expr) : MetaM Nat := do
    if buffered then
      if let some n := ranges.lookup i.consumeMData then return n - 1
    return indexHigh (← getEnv) sizes 8 i
  let guardAccess (a i : Expr) : MetaM Bool := do
    unless indirect ranges i do return false
    let some n ← extent sizes a | return true
    return (← high i) ≥ n
  let read (a i : Expr) : MetaM Name := do
    return if !below.contains i && (← guardAccess a i) then ``guardedLoad else ``load
  let bind (x : Expr) (rule : Name) (args : Array Expr) : MetaM Simp.Result := do
    let k ← withLocalDeclD `cell (← inferType x) fun y => do
      mkLambdaFVars #[y] (e.replace fun z => if z == x then some y else none)
    resultOf (← mkAppM rule (args.push k))
  -- Bind the index first so a nested literal read sees its bound.
  let table := use.find? fun z => tableRead z && !z.hasLooseBVars && (z.appArg!.find? tableRead).isNone
  if let some x := table <|> outerRead e then
    let small := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``true)
    let a := x.appFn!.appArg!
    let i := x.appArg!
    let k ← withLocalDeclD `cell (mkConst ``U256) fun y => do
      let val := mkApp2 (mkConst ``Word256.val) (mkConst ``Domain.uint) y
      let bound := mkApp2 (mkConst ``Word256.bound) (mkConst ``Domain.uint) y
      let body := e.replace fun z =>
        if z == x then some val
        else if z.isAppOfArity ``table_lt 3 && z.getArg! 0 == a && z.getArg! 1 == i then some bound
        else none
      mkLambdaFVars #[y] body
    if indirect ranges i || !buffered then
      let size := mkApp2 (mkConst ``Array.size [0]) (mkConst ``Nat) a
      let some length ← getNatValue? (← withTransparency .all <| whnf size)
        | throwError "a table has no literal length"
      if (← high i) ≥ length then
        let n := mkRawNatLit length
        let len ← mkEqRefl n
        let rule := if !buffered then ``flowLiteral else ``guardedLiteral
        return some (← resultOf (mkApp6 (mkConst rule) a i n len small k))
    return some (← resultOf (mkApp4 (mkConst ``literal) a i small k))
  if let some x := use.find? fun z => z.isAppOf ``getElem! && z.getAppNumArgs ≥ 2 && !z.hasLooseBVars &&
      z.appFn!.appArg!.hasFVar && z.getAppNumArgs == 8 && !z.appFn!.appArg!.isAppOf ``values then
    return some (← bind x (← read x.appFn!.appArg! x.appArg!) #[x.appFn!.appArg!,x.appArg!])
  if use.isAppOfArity ``arrayDigest 2 && use.appFn!.appArg!.isAppOfArity ``values 1 then
    return some (← resultOf (mkApp3 (mkConst ``arrayLoop) use.appFn!.appArg!.appArg! use.appArg! e.appArg!))
  -- Writes in the continuation belong after the loop, even when the
  -- value being stored does not depend on the loop result.
  let stores := if loop then e.appFn! else use
  -- Values shared between an old table and later operations must be
  -- captured before an update, including a loop that takes the table.
  let beforeWrite (a : Expr) : MetaM (Option Simp.Result) := do
    unless a.hasFVar do return none
    let some x := e.find? (fun z => z.isAppOfArity ``getElem! 8 && !z.hasLooseBVars &&
      z.appFn!.appArg! == a) | return none
    return some (← bind x (← read x.appFn!.appArg! x.appArg!) #[a,x.appArg!])
  if loop then
    let init := e.getArg! 2
    if let some x := e.appArg!.find? (fun z => z.isAppOfArity ``getElem! 8 && !z.hasLooseBVars &&
        z.appFn!.appArg!.hasFVar && (init.find? (· == z.appFn!.appArg!)).isSome) then
      return some (← bind x (← read x.appFn!.appArg! x.appArg!) #[x.appFn!.appArg!,x.appArg!])
  if let some x := stores.find? fun z => z.isAppOfArity ``Array.set! 4 && !z.hasLooseBVars &&
      !(z.getArg! 1).isAppOf ``Array.set! then
    if let some r ← beforeWrite (x.getArg! 1) then return some r
    let rule := if ← guardAccess (x.getArg! 1) (x.getArg! 2) then ``guardedStore else ``store
    return some (← bind x rule #[x.getArg! 1,x.getArg! 2,x.appArg!])
  return none

/-- Recognize the successful side of an index check against the fixed
    extent. The memory checker independently checks the bound on each
    direct read. Other indices still need the default on a miss. -/
private def checkedIndex (ranges : Ranges) (size p : Expr) : Option (Bool × Expr) := do
  let p := p.consumeMData
  let p := if p.isAppOfArity ``Eq 3 && p.appArg!.isConstOf ``Bool.true &&
      (p.getArg! 1).isAppOfArity ``Decidable.decide 2 then (p.getArg! 1).getArg! 0 else p
  let some (yes,i,n) := (if p.isAppOfArity ``LT.lt 4 then some (true,p.getArg! 2,p.appArg!)
    else if p.isAppOfArity ``GE.ge 4 then some (false,p.getArg! 2,p.appArg!)
    else if p.isAppOfArity ``LE.le 4 then some (false,p.appArg!,p.getArg! 2)
    else none) | none
  _root_.guard (n == size && indirect ranges i)
  return (yes,i)

/-- Keep the transformed turn out of the congruence proof for its
    continuation. In particular the array stores of one turn must not
    keep the simplifier cache of every later turn live. -/
private partial def memoryPart (ranges : Ranges) (buffered : Bool) (sizes : Extents) (size : Option Expr) (below : List Expr) (check : Expr → MetaM Expr) (pending : IO.Ref Pending)
    (ctx : Simp.Context) (e : Expr) : MetaM Simp.Result := do
  let visitState (count : Option Expr) (init : Expr) (slot : Nat) (vars : Nat) (keep : List Expr) (f : Expr) : MetaM Simp.Result := do
    lambdaBoundedTelescope f vars fun xs inner => do
      let some next := xs[slot]? | return ← memoryPart ranges buffered sizes size keep check pending ctx f
      let more ← carrySizes buffered sizes init next
      let live := buffered || (count.isSome && more.limits.length > sizes.limits.length)
      -- Keep the marker for every subtraction, including within nested
      -- turns. A non-wrapping symbolic count alone cannot justify a load.
      let ranges := match count, xs[0]? with
        | some n, some i =>
          if n.consumeMData.isAppOfArity ``wsub 2 then
            (i,(literalCount sizes 8 n).getD W) :: ranges
          else ranges
        | _,_ => ranges
      let r ← memoryPart ranges live more size keep check pending ctx inner
      if r.proof?.isNone then return {expr := ← mkLambdaFVars xs r.expr}
      let mut h ← r.getProof
      for x in xs.reverse do h ← mkFunExt (← mkLambdaFVars #[x] h)
      return {expr := ← mkLambdaFVars xs r.expr, proof? := some h}
  let pre (t : Expr) : Simp.SimpM Simp.Step := do
    -- A closed decision may become visible only after the loop state
    -- is specialized. Discard the dead arm before assigning live tables.
    if t.isAppOfArity ``_root_.ite 5 then
      let test := t.getArg! 2
      unless test.hasFVar || test.hasMVar do
        let verdict ← whnfD (mkApp2 (mkConst ``Decidable.decide) (t.getArg! 1) test)
        if verdict.isConstOf ``true then return .visit {expr := t.getArg! 3}
        if verdict.isConstOf ``false then return .visit {expr := t.appArg!}
    if t.isAppOfArity ``getElem! 8 && t.appFn!.appArg!.isAppOfArity ``values 1 then
      return .visit (← resultOf (mkApp2 (mkConst ``getValue) t.appFn!.appArg!.appArg! t.appArg!))
    if let some r ← access ranges buffered sizes below t then return .visit r
    if t.isAppOfArity ``Bind.bind 6 && ((t.getArg! 4).isAppOfArity ``Link.poke 3 ||
        (t.getArg! 4).isAppOfArity ``tableWord 2 ||
        (t.getArg! 4).isAppOfArity ``Link.parameter 2) then
      let action := t.getArg! 4
      let a := if action.isAppOf ``Link.poke then action.getArg! 0 else action
      let r ← visitState none a 0 1 below t.appArg!
      return .done {expr := mkApp t.appFn! r.expr,proof? := some (← mkCongrArg t.appFn! (← r.getProof))}
    if t.isAppOfArity ``_root_.ite 5 then
      if let some (yes,i) := size.bind (checkedIndex ranges · (t.getArg! 1)) then
        let arm (b : Bool) := memoryPart ranges buffered sizes size (if b == yes then i :: below else below) check pending ctx
        let l ← arm true (t.getArg! 3)
        let r ← arm false t.appArg!
        let f := t.appFn!.appFn!
        let proof ← mkCongr (← mkCongrArg f (← l.getProof)) (← r.getProof)
        return .done {expr := mkApp2 f l.expr r.expr,proof? := some proof}
    if t.isAppOfArity ``Link.loop 5 || t.isAppOfArity ``Link.filled 5 then
      let fn ← memoryPart ranges buffered sizes size [] check pending ctx t.appFn!.appFn!
      let visit := fun b => visitState b (t.getArg! 2)
      let body ← visit (some (t.getArg! 1)) 1 (if t.isAppOf ``Link.loop then 3 else 4) [] t.appFn!.appArg!
      let step ← if body.proof?.isSome then check (← body.getProof) else body.getProof
      Meta.resetCache
      let rest ← visit none 0 1 [] t.appArg!
      let proof ← mkCongr (← mkCongr (← fn.getProof) step) (← rest.getProof)
      let proof ← if ← Pending.cut pending body.expr then check proof else pure proof
      return .done {expr := mkApp2 fn.expr body.expr rest.expr, proof? := some proof}
    return .continue
  return (← Simp.main e ctx (methods := {pre})).1

/-- A loop result can occur both as a word and rebuilt from its value
    and bound. Reduce the structure eta expansion before sharing writes,
    so a single update passed through both views has one successor. -/
private def wordEta (e : Expr) : Expr :=
  e.replace fun t => do
    _root_.guard (t.isAppOfArity ``Word256.mk 3)
    let v := t.getArg! 1
    _root_.guard (v.isAppOfArity ``Word256.val 2 && v.getArg! 0 == t.getArg! 0)
    return v.appArg!

def memory (e : Expr) (check : Expr → MetaM Expr := pure) : MetaM Simp.Result := do
  let e := wordEta e
  let ctx ← Simp.mkContext {maxSteps := 1000000, singlePass := true, implicitDefEqProofs := false}
  -- A single allocation size stays fixed through every set and turn.
  let size : Option Expr := do
    let some xs := e.find? (·.isAppOfArity ``Array.replicate 3) | none
    let n := xs.getArg! 1
    _root_.guard (!n.hasLooseBVars && !n.hasFVar && (e.find? fun t =>
      t.isAppOfArity ``Array.replicate 3 && t.getArg! 1 != n).isNone)
    pure n
  memoryPart [] false {} size [] check (← IO.mkRef {}) ctx e

/-- Only duplicate small turns when the pass number actually specializes
    the inner loop. Bound the total size of the duplicated expressions. -/
private def splitPass? (e : Expr) : MetaM (Option Simp.Result) := do
  unless e.isAppOfArity ``Link.loop 5 do return none
  let #[state,count,init,turn,rest] := e.getAppArgs | return none
  let some n ← getNatValue? count | return none
  unless 2 ≤ n && n ≤ 4 do return none
  lambdaTelescope turn fun xs inner => do
    let #[i,a,k] := xs | return none
    let inner := inner.consumeMData
    unless inner.isAppOfArity ``Link.loop 5 do return none
    let #[t,m,b,body,last] := inner.getAppArgs | return none
    unless state == t && (← getNatValue? m).getD 0 ≥ 16 do return none
    let fv := (collectFVars {} body).fvarSet
    let countVars := (collectFVars {} m).fvarSet
    if xs.any (countVars.contains ·.fvarId!) || fv.contains a.fvarId! || fv.contains k.fvarId! then return none
    unless fv.contains i.fvarId! do return none
    if n * (← (ShareCommon.shareCommon' body).numObjs) > 4096 then return none
    unless ← isDefEqGuarded b a do return none
    unless ← isDefEqGuarded last (mkApp2 (mkConst ``Link.leave) state k) do return none
    let f ← mkLambdaFVars #[i] body
    let h := mkAppN (mkConst ``splitPasses) #[state,count,m,init,f,rest]
    let mut next := rest
    for j in (List.range n).reverse do
      let more := mkAppN (mkConst ``Link.loop) #[state,m,.bvar 0,f.beta #[mkNatLit j],next]
      next := mkLambda `x .default state more
    return some {expr := next.beta #[init], proof? := some h}

def expandPasses (e : Expr) : MetaM Simp.Result := do
  let post (x : Expr) : Simp.SimpM Simp.Step := do
    if let some r ← splitPass? x then return .done r
    return .continue
  return (← Simp.main e (← Simp.mkContext {maxSteps := 1000000, singlePass := true, implicitDefEqProofs := false}) (methods := {post})).1

private def buffered (ps : Expr) : MetaM (Option Simp.Result) := do
  let mut rest := ps
  let mut parts := #[]
  while rest.isAppOfArity ``List.cons 3 do
    let p := rest.appFn!.appArg!
    unless p.isAppOf ``Prod.mk && p.appArg!.isAppOf ``Prod.mk do return none
    parts := parts.push (p,rest.appArg!)
    rest := rest.appArg!
  unless rest.isAppOf ``List.nil && parts.size > 7 do return none
  let mut bs ← mkListLit (mkConst ``Nat) []
  let mut h ← mkEqRefl bs
  for (p,tail) in parts.reverse do
    let x := p.appFn!.appArg!
    let o := p.appArg!.appFn!.appArg!
    let n := p.appArg!.appArg!
    let some off ← getNatValue? o | return none
    let some len ← getNatValue? n | return none
    unless off + len ≤ 32 do return none
    let ok ← mkDecideProof (← mkAppM ``LE.le #[mkNatLit (off+len),mkNatLit 32])
    h := mkAppN (mkConst ``bytePart) #[x,o,n,tail,bs,ok,h]
    let v := mkApp2 (mkConst ``wshr) (mkNatLit (8*(32-off-len))) x
    bs ← mkAppM ``List.append #[mkApp2 (mkConst ``bytesOf) n v,bs]
  return some (← resultOf (mkApp3 (mkConst ``wide) ps bs h))

/-- Supply the size premise of the calldata-copy rule from the field
    width. A length outside the proved range cannot acquire a guard here. -/
def shortSlice (e : Expr) : MetaM (Option Simp.Result) := do
  if e.isAppOfArity ``digestWord 1 then return ← buffered e.appArg!
  if e.isAppOfArity ``window 6 then
    let some n ← getNatValue? e.appArg! | return none
    if n > 128 then return none
    let r ← whnfD e
    if r.isAppOf ``List.cons || r.isAppOf ``List.nil then return some {expr := r}
  unless e.isAppOfArity ``action 2 do return none
  let x := e.appArg!
  let header := x.isAppOfArity ``Surface.Pure.keccakPrefixSlice 2
  unless header || x.isAppOfArity ``Surface.Pure.keccakBytes 2 do return none
  if header && !x.appArg!.isAppOf ``CallArray.mk then return none
  let pair := if header then x.appArg! else x
  let len := pair.appArg!
  let off := pair.appFn!.appArg!
  let rule := if header then mkApp (mkConst ``prefixed) x.appFn!.appArg! else mkConst ``slice
  let prove (h : Expr) := resultOf (mkApp3 rule off len h)
  if !len.hasFVar then
    let lt ← mkLt len (mkNatLit (2^64))
    if (← whnfD (← mkDecide lt)).isConstOf ``true then return some (← prove (← mkDecideProof lt))
  if len.isAppOfArity ``wand 2 then
    for (mask,lemma) in [(len.appArg!,``maskedLength),(len.appFn!.appArg!,``maskedLengthLeft)] do
      if mask.hasFVar || mask.hasMVar then continue
      let lt ← mkLt mask (mkNatLit (2^64))
      if (← whnfD (← mkDecide lt)).isConstOf ``true then
        return some (← prove (mkApp3 (mkConst lemma) len.appFn!.appArg! len.appArg! (← mkDecideProof lt)))
  if len.getAppNumArgs < 2 then return none
  let base := len.appFn!.appArg!
  let count := len.appArg!
  if count.getAppNumArgs < 2 then return none
  let (x,s) := if count.isAppOf ``wshr then (count.appArg!,count.appFn!.appArg!) else (count.appFn!.appArg!,count.appArg!)
  unless x.isAppOfArity ``Word256.val 2 && !base.hasFVar && !s.hasFVar do return none
  let h := mkApp3 (mkConst ``shifted) base s x.appArg!
  let t ← inferType h
  unless t.isForall && (← isDefEqGuarded t.bindingBody! (← mkLt len (mkNatLit (2^64)))) do return none
  unless (← whnfD (← mkDecide t.bindingDomain!)).isConstOf ``true do return none
  return some (← prove (mkApp h (← mkDecideProof t.bindingDomain!)))

/-- Lift one call-dependent word. Neither loop-local arguments nor
    expressions still using the call may escape their binder. -/
def contextualRead (e : Expr) (shared := false) : MetaM (Option Simp.Result) := do
  unless e.isAppOfArity ``contextual 2 do return none
  withLocalDeclD `c (mkConst ``CallCtx) fun c => do
    let body := e.appArg!.beta #[c]
    let kinds := [(``Surface.loadWord,``callRead),(``Surface.keccakNat,``callWords),
      (``Surface.keccakPacked,``callPacked)]
    -- Splitting a bind can turn a single array update that includes
    -- a calldata read into two writes with distinct argument binders.
    -- Lift reads shared by the two sides before splitting the action.
    if shared && !body.isAppOfArity ``Bind.bind 6 then return none
    let scope := if shared then body.getArg! 4 else body
    let some read := scope.find? fun t => !t.hasLooseBVars && kinds.any (t.isAppOfArity ·.1 2) &&
        t.appFn!.appArg!.containsFVar c.fvarId! && !t.appArg!.containsFVar c.fvarId! &&
        (!shared || (body.appArg!.find? (· == t)).isSome)
      | return none
    let some (_,name) := kinds.find? (read.isAppOf ·.1) | return none
    let k ← withLocalDeclD `v (mkConst ``Nat) fun v => do
      mkLambdaFVars #[c,v] (body.replace fun x => if x == read then some v else none)
    let h := mkApp3 (mkConst name) e.appFn!.appArg! read.appArg! k
    let some (_,lhs,rhs) := (← inferType h).eq? | return none
    unless ← isDefEqGuarded lhs e do return none
    return some {expr := rhs, proof? := some h}

end Tarn.Tx.FromPure
