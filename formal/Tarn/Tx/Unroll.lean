/- Specialize a counted turn before its words are numbered. Each copy
   receives exactly the previous copy's state. The proof relates the two
   entries at the same call, including every answer to an open action. -/
import Tarn.Tx.Affine
import Tarn.Tx.SignedLink
import Tarn.Surface.Read.Link

namespace Tarn.Tx.Link

variable {σ α : Type}

/-- A turn may use its continuation only at the current call. -/
def Local (f : (σ → Entry) → Entry) : Prop :=
  ∀ cd (k l : σ → Entry), (∀ a, k a cd = l a cd) → f k cd = f l cd

theorem Local.send (x : σ) : Local (fun k => k x) :=
  fun _ _ _ eq => eq x

theorem Local.bind (a : Tx α) (f : α → (σ → Entry) → Entry) (ok : ∀ x, Local (f x)) :
    Local (fun k => a >>= fun x => f x k) := by
  intro cd k l agree
  exact congrArg (fun g s => Run.bind (a cd s) g) (funext fun x => ok x cd k l agree)

theorem Local.nested (n : Nat) (init : α) (turn : Nat → α → (α → Own → Run) → Entry)
    (f : α → (σ → Entry) → Entry) (ok : ∀ x, Local (f x)) :
    Local (fun k => loop n init turn (fun x => f x k)) := by
  intro cd k l agree
  suffices ∀ r x, loopFrom n turn (fun a => f a k) cd r x =
      loopFrom n turn (fun a => f a l) cd r x from this n init
  intro r
  induction r with
  | zero => exact fun x => ok x cd k l agree
  | succ r ih =>
    intro x
    rw [loopFrom,loopFrom,funext ih]

def turnCopies (turn : Nat → σ → (σ → Entry) → Entry) (rest : σ → Entry) :
    Nat → Nat → σ → Entry
  | 0, _, x => rest x
  | r+1, i, x => turn i x (turnCopies turn rest r (i+1))

theorem unroll (n : Nat) (init : σ) (turn : Nat → σ → (σ → Entry) → Entry)
    (rest : σ → Entry) (ok : ∀ i x, Local (turn i x)) :
    loop n init (fun i x next => turn i x (leave next)) rest = turnCopies turn rest n 0 init := by
  funext cd
  let body := fun i x next => turn i x (leave next)
  have h (r : Nat) (hr : r ≤ n) (x : σ) :
      loopFrom n body rest cd r x = turnCopies turn rest r (n-r) x cd := by
    induction r generalizing x with
    | zero => rfl
    | succ r ih =>
      rw [loopFrom,Nat.min_eq_left hr,turnCopies,show n-(r+1)+1 = n-r by omega]
      exact ok _ x cd _ _ (ih (by omega))
  have last := h n (Nat.le_refl _) init
  rw [Nat.sub_self] at last
  exact last

/-- Specialize a small bounded count to literal cases. No value of the
    count is assumed from a workload. -/
def chooseCount (n : Nat) (k : Nat → Entry) : Nat → Nat → Entry
  | 0, lo => k lo
  | r+1, lo => if n = lo then k lo else chooseCount n k r (lo+1)

theorem masked (x mask : Nat) (k : Nat → Entry) :
    k (wand x mask) = chooseCount (wand x mask) k mask 0 := by
  let n := wand x mask
  have aux (r lo : Nat) (a : lo ≤ n) (b : n ≤ lo+r) : k n = chooseCount n k r lo := by
    induction r generalizing lo with
    | zero => rw [chooseCount,show lo = n by omega]
    | succ r ih =>
      rw [chooseCount]
      split
      · congr
      · exact ih _ (by omega) (by omega)
  exact aux mask 0 (Nat.zero_le _) (by rw [Nat.zero_add]; exact Nat.and_le_right)

end Tarn.Tx.Link

namespace Tarn.Tx.Specialize
open Lean Meta

/-- Abstract the one tail edge. A fork, break, or a nested turn that
    captures the edge has no such derivation. -/
private partial def spine (next k e : Expr) : MetaM (Option (Expr × Expr)) := do
  let e := e.consumeMData
  if e.isAppOfArity ``Link.leave 3 && e.getArg! 1 == next then
    return some (mkApp k e.appArg!, ← mkAppM ``Link.Local.send #[e.appArg!])
  let bind := e.isAppOfArity ``Bind.bind 6
  unless bind || e.isAppOfArity ``Link.loop 5 do return none
  let .lam name ty b _ := e.appArg!.consumeMData | return none
  withLocalDeclD name ty fun a => do
    let some (body,h) ← spine next k (b.instantiate1 a) | return none
    let f ← mkLambdaFVars #[a,k] body
    let ok ← mkLambdaFVars #[a] h
    let proof ← if bind then mkAppM ``Link.Local.bind #[e.getArg! 4,f,ok]
      else mkAppM ``Link.Local.nested #[e.getArg! 1,e.getArg! 2,e.getArg! 3,f,ok]
    return some (mkApp e.appFn! (← mkLambdaFVars #[a] body), proof)

/-- Reduce only the applications and tuple projections introduced by
    substitution. The reader still sees the original primitives. -/
private def expose (e : Expr) : MetaM Expr :=
  Meta.transform e (pre := fun t => do
    if t.isApp && t.getAppFn.isLambda then return .visit t.headBeta
    return .continue) (post := fun t => do
    if !t.hasFVar && !t.hasMVar && t.getAppNumArgs == 2 &&
        [``wmul,``wadd,``wsub].any t.isAppOf then
      if let some v := (← ofExceptKernelException (Lean.Kernel.whnf (← getEnv) {} t)).rawNatLit? then
        return .done (mkNatLit v)
    if t.isAppOfArity ``wand 2 && !t.appArg!.hasFVar && !t.appArg!.hasMVar then
      if let some v := (← ofExceptKernelException (Lean.Kernel.whnf (← getEnv) {} t.appArg!)).rawNatLit? then
        return .done (mkApp t.appFn! (mkNatLit v))
    if t.isAppOf ``Prod.fst || t.isAppOf ``Prod.snd || t.isAppOf ``Word256.val then
      if let some u ← unfoldDefinition? t then
        if let some x ← reduceProj? u then return .visit x
    return .done t)

private def wordBound (e : Expr) : Option Expr := do
  let name ← if e.isAppOfArity ``wadd 2 then some ``Link.add_lt
    else if e.isAppOfArity ``wsub 2 then some ``Link.sub_lt
    else if e.isAppOfArity ``wmul 2 then some ``Link.mul_lt else none
  return mkAppN (mkConst name) e.getAppArgs

/-- Construct a modular law from the inside out. In particular, do not
    treat natural subtraction truncated at zero as word subtraction. -/
private partial def linear (i e : Expr) : MetaM (Option Expr) := do
  if i == e then return some (mkConst ``DAG.Linear.index)
  if !e.containsFVar i.fvarId! then return some (mkApp (mkConst ``DAG.Linear.fixed) e)
  unless (wordBound e).isSome do return none
  let a := e.getArg! 0
  let b := e.getArg! 1
  if e.isAppOf ``wmul then
    if !a.containsFVar i.fvarId! then
      let some y ← linear i b | return none
      return some (← mkAppM ``DAG.Linear.scale #[a,y])
    if b.containsFVar i.fvarId! then return none
    let some x ← linear i a | return none
    return some (← mkAppM ``DAG.Linear.times #[x,b])
  let some x ← linear i a | return none
  let some y ← linear i b | return none
  if e.isAppOf ``wadd then return some (← mkAppM ``DAG.Linear.plus #[x,y])
  let some bound := wordBound b | return none
  let ty ← inferType y
  let some hb := wordBound (ty.getArg! 1) | return none
  let some hd := wordBound (ty.getArg! 2) | return none
  return some (← mkAppM ``DAG.Linear.minus #[x,y,← mkLambdaFVars #[i] bound,hb,hd])

/-- Match the expression itself, independently of the operation that
    consumes it. A single add costs as much as advancing another word. -/
def carry (e : Expr) : MetaM (Option Simp.Result) := do
  unless e.isAppOfArity ``Link.loop 5 do return none
  let #[state,n,init,turn,rest] := e.getAppArgs | return none
  if (state.find? (·.isConstOf ``Array)).isSome then return none
  let buffer := state.isAppOf ``Prod && state.appArg!.isAppOf ``List
  if !buffer && (state.find? (·.isConstOf ``List)).isSome then return none
  withLocalDeclD `i (mkConst ``Nat) fun i => do
    let body := turn.beta #[i]
    let eligible (t : Expr) := !t.hasLooseBVars && (wordBound t).isSome &&
      t.getAppArgs.any fun x => (wordBound x).isSome && x.containsFVar i.fvarId!
    let some term := body.find? eligible | return none
    let some law ← linear i term | return none
    let some bound := wordBound term | return none
    let ty ← inferType law
    let a := ty.getArg! 1
    let d := ty.getArg! 2
    if d.hasFVar then return none
    let some delta := (← ofExceptKernelException (Lean.Kernel.whnf (← getEnv) {} d)).rawNatLit? | return none
    if delta == 0 then return none
    let step ← withLocalDeclD `cursor (mkConst ``Nat) fun p =>
      mkLambdaFVars #[i,p] (body.replace fun t => if t == term then some p else none)
    let h ← mkAppM (if buffer then ``Link.inductionBuffer else ``Link.inductionWord)
      #[n,init,← mkLambdaFVars #[i] term,a,mkNatLit delta,law,← mkLambdaFVars #[i] bound,step,rest]
    let some (_,_,rhs) := (← inferType h).eq? | return none
    let rhs ← Meta.transform (← expose rhs) (post := fun t => do
      if t.isAppOfArity ``Link.leave 3 && t.appFn!.appArg!.isLambda then
        let call := t.appFn!.appArg!.beta #[t.appArg!]
        if call.isApp && call.appFn!.isFVar then
          return .done (← mkAppM ``Link.leave #[call.appFn!,← expose call.appArg!])
      return .done t)
    return some {expr := rhs, proof? := some h}

def expand (e : Expr) (bytes : Nat) (budget : IO.Ref Nat) : MetaM (Option Simp.Result) := do
  unless e.isAppOfArity ``Link.loop 5 do return none
  let #[state,count,init,turn,rest] := e.getAppArgs | return none
  let literal := !count.isAppOfArity ``wand 2
  let some n ← getNatValue? (if literal then count else count.appArg!) | return none
  unless 2 ≤ n && n ≤ 96 do return none
  unless literal || (n ≤ 3 && (rest.find? (·.isAppOf ``Link.loop)).isNone) do return none
  if (state.find? (·.isConstOf ``Array)).isSome then return none
  -- Approximate the instruction bytes of a copy from the shared term.
  -- Price the actual runtime again after layout. Large append runs keep
  -- their streaming cursor rather than keeping all the results live.
  let work ← (ShareCommon.shareCommon' turn).numObjs
  if work > 4*bytes then return none
  let tailWork ← (ShareCommon.shareCommon' rest).numObjs
  let weight := if literal then work * (n-1)
    else work * (n*(n+1)/2) + n * tailWork
  if n > 12 && (state.find? (·.isConstOf ``List)).isSome then return none
  if weight > (← budget.get) then return none
  let entry := mkConst ``Link.Entry
  withLocalDeclD `i (mkConst ``Nat) fun i => withLocalDeclD `x state fun x => do
    let nextTy ← mkArrow state (← mkArrow (mkConst ``Own) (mkConst ``Run))
    withLocalDeclD `next nextTy fun next => do withLocalDeclD `k (← mkArrow state entry) fun k => do
      let some (body,h) ← spine next k (turn.beta #[i,x,next]) | return none
      if body.containsFVar next.fvarId! then return none
      let f ← mkLambdaFVars #[i,x,k] body
      let ok ← mkLambdaFVars #[i,x] h
      let proof ← mkAppM ``Link.unroll #[count,init,f,rest,ok]
      let flatten (fn : Expr) (times : Nat) := do
        let mut tail := rest
        for j in (List.range times).reverse do
          tail ← mkLambdaFVars #[x] (fn.beta #[mkNatLit j,x,tail])
        expose (tail.beta #[init])
      let (flat,proof) ← if literal then pure (← flatten f n,proof) else
        withLocalDeclD `times (mkConst ``Nat) fun times => do
          let fn ← mkLambdaFVars #[times] (f.replace fun t => if t == count then some times else none)
          let k ← mkLambdaFVars #[times] (← mkAppM ``Link.turnCopies #[mkApp fn times,rest,times,mkNatLit 0,init])
          let h ← mkAppM ``Link.masked #[count.getArg! 0,count.getArg! 1,k]
          let mut result ← flatten (fn.beta #[mkNatLit n]) n
          for j in (List.range n).reverse do
            let test ← mkEq count (mkNatLit j)
            let branch ← flatten (fn.beta #[mkNatLit j]) j
            let ty := mkApp (mkConst ``Tx) (toTypeExpr (List Nat))
            result ← mkAppOptM ``ite #[some ty,some test,none,some branch,some result]
          return (result,← mkEqTrans proof h)
      budget.modify (· - weight)
      return some {expr := flat,proof? := some proof}

def entry (value : Expr) : MetaM Simp.Result := do
  unless (value.find? (·.isAppOf ``Link.loop)).isSome do return {expr := value}
  let path := (← IO.FS.realPath (← getFileName)).parent.getD "." / ".lake" / "turns"
  unless ← path.pathExists do return {expr := value}
  let bytes := min 24576 ((← IO.FS.readFile path).trimAscii.toString.toNat?.getD 0)
  if bytes == 0 then return {expr := value}
  -- Charge the whole entry for duplicated nodes, including nested
  -- copies. The limit is independent of the deployment objective.
  let budget ← IO.mkRef 22000
  let changed ← IO.mkRef false
  let post (e : Expr) : Simp.SimpM Simp.Step := do
    let r ← match ← expand e bytes budget with
      | some r => pure (some r)
      | none => carry e
    let some r := r | return .continue
    changed.set true
    return .done r
  let (r,_) ← Simp.main value (← Simp.mkContext {zeta := false, iota := false, maxSteps := 1000000}) (methods := {post})
  if !(← changed.get) then return {expr := value}
  return r

/-- Check the new entry against the original declaration. The ordinary
    reader proves the other half, from this entry to the numbered graph. -/
def link (name : Name) : MetaM Name := do
  let source := name ++ `specialized
  let .defnInfo info ← getConstInfo source | throwError "expected the normalized entry {source}"
  let result ← entry info.value
  if result.proof?.isNone then return `specialized
  let chosen := name ++ `expanded
  addDecl (.defnDecl {info with name := chosen, value := result.expr})
  Read.checkEquation (chosen ++ `same) (mkConst name) (mkConst chosen)
    (← mkEqTrans (mkConst (source ++ `same)) (← result.getProof))
  logInfo m!"[turns] linked {name}"
  return `expanded

end Tarn.Tx.Specialize
