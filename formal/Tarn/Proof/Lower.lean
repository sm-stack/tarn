import Lean
import Tarn.Proof.Range
import Tarn.Surface.SurfaceAbi
import Tarn.Surface.For
import Tarn.Surface.CoreRead

namespace Tarn.Read

open Lean Meta

private theorem boundedTurns {σ : Type} (n : Nat) (f g : Nat → σ → May (ForInStep σ))
    (inv : σ → Prop) (step : ∀ r s, 0 < r → r ≤ n → inv s →
      f r s = g r s ∧ ∀ t, g r s = .ok (.yield t) → inv t)
    (k : Nat) (s : σ) (hk : k ≤ n) (hs : inv s) : loopExc f k s = loopExc g k s := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih =>
    obtain ⟨eq, keep⟩ := step (k+1) s (by omega) hk hs
    rw [loopExc, loopExc, eq]
    cases h : g (k+1) s with
    | error => rfl
    | ok next =>
      cases next with
      | done => rfl
      | yield t => exact ih t (by omega) (keep t h)

-- Each successful update preserves the size, so both accesses at this
-- loop's index are in bounds. Keep the Core loop for the action reader.
private theorem boundedUpdate {α : Type} [Inhabited α] (xs : Array α)
    (f : Nat → Array α → α → α) :
    Core.forLoop (m := Surface.Pure) xs.size xs (fun i a =>
      Core.seq (Core.arrGet a i) fun x =>
        Core.seq (Core.arrSet a i (f i a x)) fun b => Core.ret (.cont b)) =
    Core.forLoop xs.size xs (fun i a => Core.ret (.cont (a.set! i (f i a a[i]!)))) := by
  funext cd
  rw [Ap.coreLoop, Ap.coreLoop]
  refine boundedTurns xs.size _ _ (fun a => a.size = xs.size) ?_ _ _ (Nat.le_refl _) rfl
  intro r a hr hn ha
  have hi : xs.size - min r xs.size < a.size := by omega
  simp only [Ap.coreSeq, Ap.coreGet, Ap.coreSet, Ap.coreRet, hi, ite_true, Except.bind]
  exact ⟨trivial, fun t ht => by cases ht; simpa using ha⟩

private def boundedHead (x : Expr) : MetaM Expr := do
  limited (← getTransparency) (whnf x)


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
theorem flagFalse (a : Bool) : ((!a) = true) = (a.toNat = 0) := by cases a <;> simp
theorem addrLt (a b : Address) : (a < b) ↔ a.val < b.val := Iff.rfl
theorem addrLe (a b : Address) : (a ≤ b) ↔ a.val ≤ b.val := Iff.rfl
theorem addrGt (a b : Address) : (a > b) ↔ b.val < a.val := Iff.rfl
theorem addrGe (a b : Address) : (a ≥ b) ↔ b.val ≤ a.val := Iff.rfl

theorem boolEq (a b : Nat) : (decide (a = b)).toNat = weq a b := by
  by_cases h : a = b <;> simp [weq, h]

theorem natFlag (a b : Nat) : (a == b).toNat = weq a b := by simp [beq_iff_eq, weq, Bool.toNat]
theorem boolLt (a b : Nat) : (decide (a < b)).toNat = wlt a b := by
  by_cases h : a < b <;> simp [wlt, h]

theorem boolLe (a b : Nat) : (decide (a ≤ b)).toNat = wiszero (wlt b a) := by
  by_cases h : a ≤ b
  · simp [h, wlt, wiszero, Nat.not_lt.mpr h]
  · simp [h, wlt, wiszero, Nat.lt_of_not_ge h]

theorem boolDecide (p : Prop) [Decidable p] : (decide p).toNat = if p then 1 else 0 := by
  split <;> simp_all

theorem boolIf (p : Prop) [Decidable p] (a b : Bool) :
    (if p then a else b).toNat = if p then a.toNat else b.toNat := by split <;> rfl

theorem addrFlag (a b : Address) : (a == b).toNat = weq a.val b.val := boolEq ..
theorem fpFlag {p : Nat} (a b : Fp p) : (a == b).toNat = weq a.val b.val := boolEq ..

theorem flagLt (a b : Nat) : (a < b) = (wlt a b ≠ 0) := by
  by_cases h : a < b <;> simp [wlt, h]

def nominal (t : Expr) : Bool :=
  t.isAppOf ``Word256 || t.isAppOf ``IntN || t.isConstOf ``Address || t.isAppOf ``Fp

def variant (env : Environment) (n : Name) : Bool := Id.run do
  if n == ``Option then return true
  let some (.inductInfo i) := env.find? n | return false
  return !i.isRec && i.numIndices == 0 && i.ctors.length > 1 &&
    (env.getModuleIdxFor? n).all fun idx =>
      ![`Init, `Std, `Lean, `Tarn].contains env.header.moduleNames[idx.toNat]!.getRoot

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

-- A negated word flag needs only ISZERO, even inside a selector branch.
theorem chooseZeroOne (x : Nat) : choose x (0 % 2^256) (1 % 2^256) = wiszero x := rfl

-- The low-level word comparison notation tests a flag against zero.
-- Drop the extra inversion when turning that test into a selection.
private theorem chooseFlag (x a b : Nat) :
    (if x ≠ 0 then a else b) = choose x a b := by
  by_cases h : x = 0 <;> simp [choose, h]

theorem chooseEq (x y a b : Nat) :
    (if x = y then a else b) = choose (weq x y) a b := by
  by_cases h : x = y <;> simp [choose, weq, h]

theorem chooseNe (x y a b : Nat) :
    (if x ≠ y then a else b) = choose (weq x y) b a := by
  by_cases h : x = y <;> simp [choose, weq, h]

theorem chooseLt (x y a b : Nat) :
    (if x < y then a else b) = choose (wlt x y) a b := by
  by_cases h : x < y <;> simp [choose, wlt, h]

theorem chooseLe (x y a b : Nat) :
    (if x ≤ y then a else b) = choose (wlt y x) b a := by
  by_cases h : x ≤ y
  · simp [choose, wlt, h, Nat.not_lt.mpr h]
  · simp [choose, wlt, h, Nat.lt_of_not_ge h]

-- Keep word bindings shared in large loop bodies and hash chains. Expose
-- Boolean expressions so their consumers can apply the flag lemmas.
private def exposeFlags (e : Expr) : CoreM Expr :=
  Core.transform e (post := fun x => do
    if let .letE _ ty val body _ := x then
      if val.isBVar || val.isFVar || ty.isConstOf ``Bool || inlineArray ty val body then
        return .done (body.instantiate1 val)
      -- The bound proof needs the value of a named range endpoint.
      if ty.isConstOf ``Nat && [``wand, ``wmod, ``wsub].any val.isAppOf &&
          body.getUsedConstants.contains ``Surface.foldRange then
        let id ← mkFreshFVarId
        let named := body.instantiate1 (.fvar id)
        if (named.find? fun r => r.isAppOfArity ``Surface.foldRange 5 &&
            ((r.getArg! 1).containsFVar id || (r.getArg! 2).containsFVar id)).isSome then
          return .done (body.instantiate1 val)
    return .continue)

/-- Erase the type of each limb at its producer, leaving one array for the
    memory reader. No map loop or second buffer is generated. -/
theorem limbIf {d : Domain} (p : Prop) [Decidable p] (a b : Array (Word256 d)) :
    (if p then a else b).map Word256.val = if p then a.map Word256.val else b.map Word256.val := by
  split <;> rfl

theorem limbSet {d : Domain} (xs : Array (Word256 d)) (i : Nat) (x : Word256 d) :
    (xs.set! i x).map Word256.val = (xs.map Word256.val).set! i x.val :=
  Array.map_setIfInBounds

theorem limbReplicate {d : Domain} (n : Nat) (x : Word256 d) :
    (Array.replicate n x).map Word256.val = Array.replicate n x.val :=
  Array.map_replicate

theorem limbLiteral {d : Domain} (xs : List (Word256 d)) :
    (Array.mk xs).map Word256.val = Array.mk (xs.map Word256.val) :=
  List.map_toArray

theorem limbGet {d : Domain} (xs : Array (Word256 d)) (i : Nat) :
    xs[i]!.val = (xs.map Word256.val)[i]! := by
  by_cases h : i < xs.size
  · rw [getElem!_pos xs i (by exact h), getElem!_pos (xs.map Word256.val) i (by simpa using h), Array.getElem_map]
  · rw [getElem!_neg xs i (by exact h), getElem!_neg (xs.map Word256.val) i (by simpa using h)]
    rfl

/-- Keep the public fold over Lean ranges and lower its step to a countdown. -/
theorem foldRange_core {α : Type} (lo hi : Nat) (init : α) (step : Nat → α → α) :
    Surface.foldRange lo hi init step =
      Core.rangePure (hi - lo) init (fun r a => .yield (step (hi - min r (hi - lo)) a)) := by
  unfold Surface.foldRange Core.rangePure
  rw [range_fold]
  suffices ∀ k i a, lo ≤ i → i + k = max lo hi →
      (List.range' i k).foldl (fun a j => step j a) a =
        loopId (fun r s => ForInStep.yield (step (hi - min r (hi - lo)) s)) k a from
    this (hi-lo) lo init (by omega) (by omega)
  intro k
  induction k with
  | zero => intros; rfl
  | succ k ih =>
    intro i a h he
    rw [List.range'_succ, List.foldl_cons, loopId, show hi - min (k+1) (hi-lo) = i by omega]
    exact ih (i+1) _ (by omega) (by omega)

/-- info: 'Tarn.Read.foldRange_core' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms foldRange_core

/-- Convert a pure, non-breaking range to a countdown. The word
    subtraction is exact on every turn that actually runs. -/
theorem rangeFold (lo hi init : Nat) (f : Nat → Nat → Nat)
    (hl : lo ≤ hi) (hh : hi < 2^256) :
    Surface.foldRange lo hi init f =
      iterate (wsub hi lo) init (fun r x => f (wsub hi r) x) := by
  have sub (r : Nat) (hr : r ≤ hi) : wsub hi r = hi - r := by
    unfold wsub
    rw [Nat.add_sub_assoc hr, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  rw [foldRange_core]
  unfold Core.rangePure
  rw [sub lo hl]
  generalize hn : hi - lo = n
  suffices ∀ k x, k ≤ n → loopId (fun r s => ForInStep.yield (f (hi - min r n) s)) k x =
      iterate k x (fun r s => f (wsub hi r) s) from this n init (Nat.le_refl _)
  intro k
  induction k with
  | zero => intros; rfl
  | succ k ih =>
    intro x hk
    rw [loopId, iterate, Nat.min_eq_left hk, sub (k+1) (by omega)]
    exact ih _ (by omega)

theorem rangeCascade (lo hi init : Nat) (f : Nat → Nat → Nat)
    (hl : lo ≤ hi) (hh : hi < 2^256) :
    Surface.foldRange lo hi init f =
      uptoFrom hi 0 (wsub hi lo) (fun n => iterate n init (fun r x => f (wsub hi r) x)) := by
  rw [rangeFold lo hi init f hl hh, upto_eq _ _ _ (wsub_le hi lo hi hl (Nat.le_refl _) hh)]

theorem countCascade (n limit init : Nat) (f : Nat → Nat → Nat)
    (hn : n ≤ limit) (hh : limit < 2^256) :
    Surface.foldRange 0 n init f =
      uptoFrom limit 0 n (fun k => iterate k init (fun r x => f (wsub k r) x)) := by
  have lt : n < 2^256 := by omega
  rw [rangeFold 0 n init f (Nat.zero_le _) lt, upto_eq _ _ _ hn]
  simp [wsub, Nat.add_mod_left, Nat.mod_eq_of_lt lt]

/-- What a number is at most, where that is plain: the number, what bounds
    it as a term, and the proof. Of a number written, a mask or a
    remainder by one, a number written less one no greater, and what a
    `let` names. -/
partial def bound (e : Expr) : MetaM (Option (Nat × Expr × Expr)) := do
  let e ← instantiateMVars e
  let lit (x : Expr) : Option Nat := x.nat? <|> x.rawNatLit?
  if let some v := lit e then return some (v, e, mkApp (mkConst ``Nat.le_refl) e)
  if let .fvar x := e then
    let some v ← x.getValue? | return none
    return ← bound v
  if e.isAppOfArity ``Surface.nibbleAt 2 then return ← bound (← withTransparency .all <| unfoldDefinition e)
  if e.isAppOfArity ``wand 2 || e.isAppOfArity ``wmod 2 then
    let (a, b) := (e.appFn!.appArg!, e.appArg!)
    let mod := e.isAppOf ``wmod
    if let (some m, true) := (lit b, mod) then
      return some (m - 1, ← mkAppM ``HSub.hSub #[b, mkNatLit 1], mkApp2 (mkConst ``wmod_le) a b)
    if let some m := lit b then return some (m, b, mkApp2 (mkConst ``wand_le_right) a b)
    if let (some m, false) := (lit a, mod) then
      return some (m, a, mkApp2 (mkConst ``wand_le_left) a b)
    return none
  if e.isAppOfArity ``wsub 2 then
    let (a, b) := (e.appFn!.appArg!, e.appArg!)
    let some m := lit a | return none
    let some (v, c, hb) ← bound b | return none
    unless v ≤ m && m < 2 ^ 256 do return none
    let hc ← mkDecideProof (← mkAppM ``LE.le #[c, a])
    let ha ← mkDecideProof (← mkAppM ``LT.lt #[a, ← mkAppM ``HPow.hPow #[mkNatLit 2, mkNatLit 256]])
    return some (m, a, mkApp6 (mkConst ``wsub_le) a b c hb hc ha)
  return none

/-- Short hash folds benefit from constant offsets and shared switch tails.
    Only specialize a single, unconditional yield. Leave large/dynamic
    counts and early exits to the normal loop reader. -/
private def hashFold? (e : Expr) : MetaM (Option Expr) := do
  unless e.isAppOfArity ``Surface.foldRange 5 && (e.getArg! 0).isConstOf ``Nat do return none
  let lit (x : Expr) := x.nat? <|> x.rawNatLit?
  let (lo,hi,start,f) := (e.getArg! 1, e.getArg! 2, e.getArg! 3, e.appArg!)
  let some (n,limit,hn) ← bound hi | return none
  if n > 32 then return none
  let hh ← mkDecideProof (← mkAppM ``LT.lt #[limit, mkNatLit (2^256)])
  if (lit hi).isNone then
    unless lit lo == some 0 && n ≤ 15 do return none
    return some (mkApp6 (mkConst ``countCascade) hi limit start f hn hh)
  let some (m,b,h) ← bound lo | return none
  unless m ≤ n && ((lit lo).isSome || n ≤ 15) do return none
  let hl ← mkAppM ``Nat.le_trans #[h, ← mkDecideProof (← mkAppM ``LE.le #[b,hi])]
  let rule := if (lit lo).isSome then ``rangeFold else ``rangeCascade
  return some (mkApp6 (mkConst rule) lo hi start f hl hh)

private theorem sumWord (a b : Nat) : wadd a b < 2^256 := Nat.mod_lt _ (by decide)

/-- Within the selected arm the guarded sum agrees with word addition. -/
theorem guardedSum {α : Type} (n cap d : Nat) (k : Nat → α) (other : α)
    (h : cap + d ≤ 2^256) :
    (if n < cap then k (n + d) else other) =
    (if n < cap then k (wadd (wmod n cap) d) else other) := by
  split
  · rw [wmod, ite_eq_right (by omega), Nat.mod_eq_of_lt (by omega), wadd, Nat.mod_eq_of_lt (by omega)]
  · rfl

-- Scratch reservations can precede the branch. Bound their extent even
-- on the unselected path, where the source never observes the buffer.
theorem guardedLength {α : Type} (n cap : Nat) (k : Nat → α) (other : α) :
    (if n ≤ cap then k n else other) =
    (if n ≤ cap then k (wmod n (cap + 1)) else other) := by
  split
  · rw [wmod, ite_eq_right (by omega), Nat.mod_eq_of_lt (by omega)]
  · rfl

-- Move the ABI encoder to the return site, where Boolean expressions
-- are still visible to the flag equations.
private theorem encodeSeq {α β : Type} (x : Surface.Pure α) (k : α → Surface.Pure Bool)
    (cd : Call) (pack : Bool → May β) :
    Except.bind (Core.seq x k cd) pack =
      Core.seq x (fun a c => Except.bind (k a c) pack) cd := by
  rw [Ap.coreSeq, Ap.coreSeq]
  cases x cd <;> rfl

private theorem encodeRet {β : Type} (b : Bool) (cd : Call) (pack : Bool → May β) :
    Except.bind ((Core.ret b : Surface.Pure Bool) cd) pack = pack b := by
  rw [Ap.coreRet]; rfl

-- A guarded update can rejoin a pure update before their shared tail.
-- Keep the guard inside its selected branch and the tail outside both.
private theorem joinGuarded {α β : Type} (p q : Prop) [Decidable p] [Decidable q]
    (a b : α) (data : List Nat) (k : α → May β) :
    (if p then k a else if q then throw data else k b) =
    ((if p then pure a else if q then throw data else pure b) >>= k) := by
  split
  · rfl
  · split <;> rfl

private theorem joinGuardedLeft {α β : Type} (p q : Prop) [Decidable p] [Decidable q]
    (a b : α) (data : List Nat) (k : α → May β) :
    (if p then if q then throw data else k a else k b) =
    ((if p then if q then throw data else pure a else pure b) >>= k) := by
  split
  · split <;> rfl
  · rfl

private def joinGuarded? (e : Expr) : MetaM (Option Expr) := do
  unless e.isAppOfArity ``_root_.ite 5 && (e.getArg! 0).isAppOf ``May do return none
  -- The unchanged arm has no let for the carried variable. Recover it
  -- by matching that arm against the continuation of the update.
  let left := (e.getArg! 3).consumeMData
  if left.isAppOfArity ``_root_.ite 5 && (left.getArg! 3).isAppOf ``throw then
    let .letE n ty a k _ := left.appArg!.consumeMData | return none
    return ← withNewMCtxDepth do
      let b ← mkFreshExprMVar ty
      unless ← withReducible <| isDefEq (k.instantiate1 b) e.appArg! do return none
      let b ← instantiateMVars b
      if b.hasExprMVar then return none
      return some (← mkAppM ``joinGuardedLeft #[e.getArg! 1, left.getArg! 1, a, b,
        (left.getArg! 3).appArg!, mkLambda n .default ty k])
  let .letE n ty a k _ := (e.getArg! 3).consumeMData | return none
  let other := e.appArg!.consumeMData
  unless other.isAppOfArity ``_root_.ite 5 && (other.getArg! 3).isAppOf ``throw do return none
  let .letE _ ty' b k' _ := other.appArg!.consumeMData | return none
  let proof := fun x y cont => mkAppM ``joinGuarded #[e.getArg! 1, other.getArg! 1, x, y,
    (other.getArg! 3).appArg!, cont]
  if ty == ty' && k == k' then return some (← proof a b (mkLambda n .default ty k))
  -- Simp can inline the scalar into both a store and the yielded state.
  unless a.isAppOf ``Array.set! && b.isApp && a.appFn! == b.appFn! do return none
  let x := a.appArg!
  let y := b.appArg!
  let cont ← withLocalDeclD `v (← inferType x) fun v =>
    mkLambdaFVars #[v] ((e.getArg! 3).replace fun t => if t == x then some v else none)
  unless cont.beta #[y] == other.appArg! do return none
  return some (← proof x y cont)

/-- Normalize only the user definitions on paths to typed operations or
    eliminators. Leave the decoder, word operations and loops opaque. -/
def lowerValue (rhs : Expr) (inline : NameSet) (links : Array Name := #[]) (share : Bool := false) : MetaM (Expr × Expr) := do
  let env ← getEnv
  let mut rules : SimpTheorems := {}
  -- Offset the shared guard's extra branch without changing single-route code.
  if (ABI.routes.getState env).size > 1 then rules ← rules.addConst ``chooseZeroOne
  for lemma in [``ABI.selectWord, ``ABI.selectInt, ``IntN.flag, ``IntN.eqVal, ``IntN.ltVal,
      ``IntN.leVal, ``IntN.gtVal, ``IntN.geVal, ``Surface.Pure.runBind, ``Surface.Pure.runPure, ``Surface.Pure.runThrow,
      ``Surface.Pure.runIf, ``List.cons_append, ``List.nil_append, ``limbIf, ``limbGet, ``limbSet, ``limbReplicate, ``limbLiteral, ``List.map_cons, ``List.map_nil, ``natFlag, ``flagAnd, ``flagOr, ``flagNot, ``flagNe, ``addrLt, ``addrLe, ``addrGt, ``addrGe,
      ``Word256.flag, ``Word256.valIf, ``boolEq, ``boolLt, ``boolIf, ``addrFlag, ``fpFlag,
      ``Word256.leVal, ``Word256.geVal, ``Word256.gtVal, ``Word256.eqVal, ``bindIf, ``raiseBind, ``pure_bind, ``bind_assoc] do
    rules ← rules.addConst lemma
  rules ← rules.addConst ``boundedUpdate
  rules ← rules.addConst ``encodeSeq
  rules ← rules.addConst ``encodeRet
  if !share then rules ← rules.addConst ``Array.size_replicate
  for link in links do rules ← rules.addConst link
  rules ← rules.addConst ``boolDecide (prio := 10)
  let ctx ← Simp.mkContext (config := {zeta := !share, implicitDefEqProofs := false, maxSteps := 500000})
    (simpTheorems := #[rules])
  let methods := Simp.mkDefaultMethodsCore #[]
  let pre : Simp.Simproc := fun e => do
    if let some n := e.getAppFn.constName? then
      -- Specialize the pure API before unfolding its implementation. The
      -- rangeFold equation proves the countdown directly for literal bounds.
      if e.isAppOfArity ``Surface.foldRange 5 then
        if let some pr ← hashFold? e then
          return .visit {expr := (← inferType pr).appArg!, proof? := some pr}
        let pr := mkAppN (mkConst ``foldRange_core) e.getAppArgs
        return .visit {expr := (← inferType pr).appArg!, proof? := some pr}
      if n == ``ForIn.forIn then throwError "legacy do-loop/ForIn is unsupported, use tarn_do"
      if e.isAppOfArity ``Core.req 4 && !(e.getArg! 2).isAppOf ``coreFlag then
        let h := mkApp2 (mkConst ``flagReq) (e.getArg! 2) e.appArg!
        return .visit {expr := (← inferType h).appArg!, proof? := some h}
      -- Distribute the consumer before erasing typed limbs. The size
      -- and payload then refer to the very same producer in each arm.
      if (`Tarn.Surface).isPrefixOf n && e.isApp then
        for x in e.getAppArgs do
          if x.isAppOfArity ``_root_.ite 5 && (x.getArg! 0).isAppOf ``Array then
            let k ← withLocalDeclD `xs (x.getArg! 0) fun a =>
              mkLambdaFVars #[a] (e.replace fun y => if y == x then some a else none)
            let pr ← mkAppM ``caseChoice #[x.getArg! 1,x.getArg! 3,x.appArg!,k]
            return .visit {expr := (← inferType pr).appArg!, proof? := some pr}
      if e.isAppOfArity ``Inhabited.default 2 && (e.getArg! 0).isConstOf ``Nat then
        if ← withTransparency .all (isDefEq e (mkNatLit 0)) then
          return .done {expr := mkNatLit 0}
      if n == ``Surface.Pure || n.getPrefix == ``Surface.Pure.runOption || ((`Tarn.Surface).isPrefixOf n && n.getString!.startsWith "inst") then
        return ← methods.pre e
      -- Expose checked arithmetic before simplifying its bind continuation.
      if n.getPrefix == ``Surface.Checked.Arithmetic || n == ``Surface.Checked.lift ||
          (e.getAppNumArgs == 6 && [``HAdd.hAdd, ``HSub.hSub, ``HMul.hMul, ``HDiv.hDiv, ``HMod.hMod].contains n &&
           (e.getArg! 2).isAppOf ``May) then
        let v ← withCanUnfoldPred (fun _ c => pure (c.name.getPrefix != `Tarn.Surface.Checked ||
          c.name == ``Surface.Checked.lift || c.name.getString!.startsWith "inst")) (boundedHead e)
        if v != e then return .visit {expr := v}
      if n == `Tarn.Surface.KeccakPart.parts && e.getAppNumArgs == 3 then
        let v ← withCanUnfoldPred (fun _ c => pure ((`Tarn.Surface).isPrefixOf c.name)) (boundedHead e)
        if v != e then return .visit {expr := v}
      -- A pattern bind may leave the call outside both arms. Push it
      -- inside before lowering their ranges and failure continuations.
      if let some info ← getMatcherInfo? n then
        if info.numDiscrs == 1 && e.getAppNumArgs == info.numParams + info.altInfos.size + 3 &&
            (e.getArg! info.numParams).isLambda && (e.getArg! info.numParams).bindingBody!.isAppOf ``Surface.Pure then
          let i := info.numParams + 1
          let x := e.getArg! i
          let t ← inferType x
          if t.isAppOf ``Option && !x.isAppOf ``Option.some && !x.isAppOf ``Option.none then
            let f ← withLocalDeclD `v t fun v =>
              mkLambdaFVars #[v] (mkAppN e.getAppFn (e.appFn!.getAppArgs.set! i v))
            let pr ← mkAppM ``Surface.Pure.runOption #[x,f,e.appArg!]
            return .visit {expr := (← inferType pr).appArg!, proof? := some pr}
      -- Unfold only the packed-lane instances selected by the source.
      -- Ordinary Nat expressions retain Lean's arithmetic and its bounds checks.
      if e.getAppNumArgs == 6 && (e.getArg! 0).isConstOf ``Nat &&
          (e.getArg! 3).getUsedConstants.any (·.getPrefix == ``Surface.Pure) then
        let v ← withCanUnfoldPred (fun _ c => pure (c.name.getPrefix != `Tarn)) (boundedHead e)
        if v != e then return .visit {expr := v}
      if inline.contains n || n == ``CallArray.get || n == ``CallArray.Reader.read || ((`Tarn.Surface).isPrefixOf n && !plainFn.hasTag env n) || n == ``currentCall || n == ``hashTwo || n == ``Word256.read || n == ``IntN.read || n == `Tarn.Bytes32.high18 ||
          n == `Tarn.CallArray.hash || n == `Tarn.CallArray.readByte || n == `Tarn.CallArray.keccak || n == `Tarn.CallArray.byteAt || n == `Tarn.CallArray.wordAtCtx || n == `Tarn.CallArray.sliceCtx || n == `Tarn.CallArray.readBytes18 || n == `Tarn.CallArray.readBytes4 then
        if let some b ← withTransparency .all (unfoldDefinition? e) then
          return .visit {expr := ← if share then exposeFlags b else pure b}
    methods.pre e
  let post : Simp.Simproc := fun e => do
    -- A normalized join returns the changed variables in each arm.
    -- Distributing its continuation would duplicate every later update.
    if e.isAppOfArity ``Bind.bind 6 && (e.getArg! 0).isConstOf ``May then
      let x := e.getArg! 4
      let pureArm := fun (a : Expr) => a.isAppOf ``_root_.Pure.pure ||
        (a.isAppOfArity ``_root_.ite 5 && (a.getArg! 3).isAppOf ``throw && a.appArg!.isAppOf ``_root_.Pure.pure)
      if x.isAppOfArity ``_root_.ite 5 && pureArm (x.getArg! 3) && pureArm x.appArg! then
        return .done {expr := e}
    if let some pr ← joinGuarded? e then
      return .done {expr := (← inferType pr).appArg!, proof? := some pr}
    -- A polymorphic checked helper may leave the call applied to the
    -- entire choice, with the result type hidden behind a reducible alias.
    if e.isAppOfArity ``_root_.ite 6 && (e.getArg! 0).isAppOf ``Surface.Pure then
      let pr ← mkAppM ``Surface.Pure.runIf #[e.getArg! 1, e.getArg! 3, e.getArg! 4, e.appArg!]
      return .visit {expr := (← inferType pr).appArg!, proof? := some pr}
    -- Keep a digest outside the inner loop when a Pure bind becomes pure.
    if share && e.isAppOfArity ``Bind.bind 6 && (e.getArg! 4).isAppOfArity ``_root_.Pure.pure 4 &&
        e.appArg!.isLambda then
      let v := (e.getArg! 4).appArg!
      if v.isAppOf ``Word256.mk then
        let x := v.appFn!.appArg!
        if x.isAppOf ``keccakOf || x.isAppOf ``keccakBytes then
          let body ← withLocalDeclD `hash (mkConst ``Nat) fun h => do
            let k := e.appArg!.bindingBody!.instantiate1 v
            return (k.replace fun a => if a.isAppOf ``Word256.val && a.appArg! == v
              then some h else none).abstract #[h]
          return .visit {expr := .letE e.appArg!.bindingName! (mkConst ``Nat) x body true}
    if e.isAppOfArity ``packedParts 3 || e.isAppOfArity ``packedPartsOf 5 then
      let typed := e.isAppOf ``packedPartsOf
      let mut xs ← mkAppM ``Array.toList #[e.getArg! (if typed then 1 else 0)]
      let cut ← mkAppM ``Prod.mk #[e.appFn!.appArg!, e.appArg!]
      let mut parts := #[]
      for _ in [:65] do
        xs ← withTransparency .all (boundedHead xs)
        if xs.isAppOf ``List.nil then
          let ty := mkApp2 (mkConst ``Prod [0,0]) (mkConst ``Nat) (← inferType cut)
          return .done {expr := ← mkListLit ty parts.toList}
        unless xs.isAppOfArity ``List.cons 3 do break
        let mut word := xs.getArg! 1
        if typed then
          word := (mkApp (e.getArg! 2) word).headBeta
        parts := parts.push (← mkAppM ``Prod.mk #[word,cut])
        xs := xs.appArg!
      throwError "packed hash expects a fixed buffer of up to 64 words: {xs}"
    -- The comparison can carry a reducible type alias or an elaborated
    -- decision instance that the discrimination tree does not match.
    if e.isAppOfArity ``_root_.ite 5 && (e.getArg! 0).isConstOf ``Nat then
      let p := (e.getArg! 1).consumeMData
      let op := p.getAppFn.constName?.getD .anonymous
      if [``Eq, ``Ne, ``LT.lt, ``GT.gt, ``LE.le, ``GE.ge].contains op && (p.getArg! 0).isConstOf ``Nat then
        let a := p.appFn!.appArg!
        let b := p.appArg!
        -- Leave the word flag intact for wordChoice? to share a single
        -- hash when the arms differ only in the order of their inputs.
        if op == ``Ne && b.nat? == some 0 && (e.getArg! 3).consumeMData.isAppOf ``keccak &&
            e.appArg!.consumeMData.isAppOf ``keccak then
          return .done {expr := e}
        if op == ``Ne && b.nat? == some 0 && a.isAppOf ``wlt then
          let pr := mkApp3 (mkConst ``chooseFlag) a (e.getArg! 3) e.appArg!
          return .visit {expr := (← inferType pr).appArg!, proof? := some pr}
        let rev := op == ``GT.gt || op == ``GE.ge
        let lemma := if op == ``Eq then ``chooseEq else if op == ``Ne then ``chooseNe
          else if op == ``LT.lt || op == ``GT.gt then ``chooseLt else ``chooseLe
        let pr := mkApp4 (mkConst lemma) (if rev then b else a) (if rev then a else b) (e.getArg! 3) e.appArg!
        return .visit {expr := (← inferType pr).appArg!, proof? := some pr}
    if e.isAppOfArity ``Bool.toNat 1 && e.appArg!.isAppOfArity ``Decidable.decide 2 then
      let d := e.appArg!
      let p := (d.getArg! 0).consumeMData
      let mut pr := mkApp2 (mkConst ``boolDecide) p d.appArg!
      if p.getAppNumArgs == 4 && (p.getArg! 0).isConstOf ``Nat then
        let a := p.getArg! 2
        let b := p.appArg!
        if p.isAppOf ``LT.lt then pr := mkApp2 (mkConst ``boolLt) a b
        if p.isAppOf ``GT.gt then pr := mkApp2 (mkConst ``boolLt) b a
        if p.isAppOf ``LE.le then pr := mkApp2 (mkConst ``boolLe) a b
        if p.isAppOf ``GE.ge then pr := mkApp2 (mkConst ``boolLe) b a
      return .visit {expr := (← inferType pr).appArg!, proof? := some pr}
    if e.isAppOfArity ``Eq 3 && e.appArg!.isConstOf ``Bool.true then
      let x := e.getArg! 1
      if x.isAppOf ``Bool.and || x.isAppOf ``Bool.or || x.isAppOf ``Bool.not || x.isAppOf ``BEq.beq then
        let pr ← if x.isAppOfArity ``Bool.not 1 then mkAppM ``flagFalse #[x.appArg!]
          else mkAppM ``flagGuard #[x]
        return .visit {expr := (← inferType pr).appArg!, proof? := some pr}
    if let some i ← discrIndex env e then
      let x := e.getArg! i
      if x.isAppOfArity ``_root_.ite 5 && variant env ((x.getArg! 0).getAppFn.constName?.getD .anonymous) then
        let f ← withLocalDeclD `v (x.getArg! 0) fun v =>
          mkLambdaFVars #[v] (mkAppN e.getAppFn (e.getAppArgs.set! i v))
        let pr ← mkAppM ``caseChoice #[x.getArg! 1,x.getArg! 3,x.appArg!,f]
        return .visit {expr := (← inferType pr).appArg!, proof? := some pr}
    if e.isAppOfArity ``Word256.val 2 || e.isAppOfArity ``IntN.val 2 || e.isAppOfArity ``Fp.val 2 || e.isAppOfArity ``Address.val 1 then
      let x := e.appArg!
      if !x.isFVar && !x.isAppOf ``CallArray.foldl && !x.isAppOf ``_root_.ite then
        let v ← withCanUnfoldPred (fun _ c => pure (c.name.getRoot != `Tarn || c.name.getPrefix == ``Word256 || c.name.getPrefix == ``IntN ||
          c.name.getPrefix == ``Fp || c.name.getPrefix == ``U256 || c.name.getPrefix == ``Address)) (boundedHead x)
        if v.isAppOf ``Word256.mk || v.isAppOf ``IntN.mk || v.isAppOf ``Fp.mk || v.isAppOf ``Address.mk then
          return .visit { expr := v.appFn!.appArg! }
    if e.isAppOfArity ``LT.lt 4 then
      unless (← boundedHead (e.getArg! 0)).isAppOf ``Word256 do return ← methods.post e
      let d := (← boundedHead (e.getArg! 0)).appArg!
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
  let rhs ← if share then exposeFlags rhs else pure rhs
  let (r, _) ← Simp.main rhs ctx {} { inner with post := outer }
  let guardPost : Simp.Simproc := fun e => do
    if e.isAppOfArity ``_root_.ite 5 then
      let p := (e.getArg! 1).consumeMData
      let strict := p.isAppOfArity ``LT.lt 4
      if (strict || p.isAppOfArity ``LE.le 4) && (p.getArg! 0).isConstOf ``Nat then
        let n := p.getArg! 2
        let arm := e.getArg! 3
        if let some cap := p.appArg!.nat? then
          let matchesLength := fun (x : Expr) =>
            if strict then x.isAppOfArity ``HAdd.hAdd 6 && (x.getArg! 4) == n &&
              x.appArg!.nat?.any (· + cap ≤ 2^32)
            else x == n && cap < 2^32
          if let some alloc := arm.find? fun x => x.isAppOfArity ``Array.replicate 3 &&
              matchesLength (x.getArg! 1) then
            let size := alloc.getArg! 1
            -- A generated bound proof can refer to the enclosing definition
            -- by name. Rebuild it from the operands before abstracting a length.
            let arm := arm.replace fun x => do
              _root_.guard (x.isAppOfArity ``Word256.mk 3)
              let v := x.getArg! 1
              _root_.guard (v.isAppOfArity ``wadd 2)
              return mkApp x.appFn! (mkApp2 (mkConst ``sumWord) (v.getArg! 0) v.appArg!)
            let k ← withLocalDeclD `len (mkConst ``Nat) fun len =>
              mkLambdaFVars #[len] (arm.replace fun x => do
                _root_.guard (x.isAppOfArity ``Array.replicate 3 && x.getArg! 1 == size)
                return mkApp2 x.appFn!.appFn! len x.appArg!)
            let pr ← if strict then do
                let partialProof := mkAppN (mkConst ``guardedSum) #[e.getArg! 0,n,p.appArg!,size.appArg!,k,e.appArg!]
                pure <| mkApp partialProof (← mkDecideProof (← boundedHead (← inferType partialProof)).bindingDomain!)
              else pure (mkAppN (mkConst ``guardedLength) #[e.getArg! 0,n,p.appArg!,k,e.appArg!])
            return .visit {expr := (← inferType pr).appArg!, proof? := some pr}
    return .done {expr := e}
  let proof ← mkEqSymm (← r.getProof)
  unless r.expr.getUsedConstants.contains ``Array.replicate do return (r.expr,proof)
  let (g,_) ← Simp.main r.expr (← Simp.mkContext (config := {zeta := false, implicitDefEqProofs := false})) {} {post := guardPost}
  return (g.expr, ← mkEqTrans (← mkEqSymm (← g.getProof)) proof)

def needsLower (env : Environment) (n : Name) : Bool :=
  [``Tarn.U256, ``Tarn.IntN, ``Tarn.I256, ``Tarn.I128, ``Tarn.Bytes32, ``Tarn.Word256, ``Tarn.Address, ``Tarn.Fp,
   ``Tarn.Surface.Pure, ``Tarn.ChainCtx, ``Tarn.CallCtx, ``Bool.and, ``Bool.or, ``Bool.toNat, ``Option.some].contains n ||
  (`Tarn.Surface).isPrefixOf n || (n != ``Option && variant env n)

end Tarn.Read
