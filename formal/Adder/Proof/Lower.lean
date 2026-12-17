import Lean
import Adder.Surface.SurfaceAbi
import Adder.Surface.For
import Adder.Surface.CoreRead

namespace Adder.Read

/-- Carry the loop invariant through yields, including loops which may
    break or revert. The ordinary array reader still proves each access. -/
private theorem boundedTurns {σ : Type} (n : Nat) (init : σ)
    (f g : Nat → σ → May (ForInStep σ)) (P : σ → Prop) (start : P init)
    (step : ∀ i s, i < n → P s → f i s = g i s ∧
      ∀ t, g i s = .ok (.yield t) → P t) :
    forIn (m := May) [0:n] init f = forIn (m := May) [0:n] init g := by
  rw [forIn_range, forIn_range]
  suffices ∀ k s, k ≤ n → P s →
      loopExc (fun r => f (n - r)) k s = loopExc (fun r => g (n - r)) k s from
    this n init (Nat.le_refl n) start
  intro k
  induction k with
  | zero => intros; rfl
  | succ k ih =>
    intro s hk hs
    obtain ⟨eq, keep⟩ := step (n - (k+1)) s (by omega) hs
    simp only [loopExc, eq]
    cases h : g (n - (k+1)) s with
    | error => rfl
    | ok next =>
      cases next with
      | done => rfl
      | yield t => exact ih t (by omega) (keep t h)

theorem boundedRead {σ : Type} (n : Nat) (init : σ)
    (f g : Nat → σ → May (ForInStep σ)) :
    forIn (m := May) [0:n] init (fun i s => if i < n then f i s else g i s) =
      forIn (m := May) [0:n] init f :=
  boundedTurns _ _ _ _ (fun _ => True) trivial fun _ _ h _ =>
    ⟨ite_eq_left h, fun _ _ => trivial⟩

theorem boundedWrite {α : Type} (xs : Array α)
    (v : Nat → Array α → α) (err : Nat → Array α → May (ForInStep (Array α))) :
    forIn (m := May) [0:xs.size] xs (fun i a =>
      if i < a.size then pure (.yield (a.set! i (v i a))) else err i a) =
    forIn (m := May) [0:xs.size] xs (fun i a => pure (.yield (a.set! i (v i a)))) := by
  apply boundedTurns _ _ _ _ (fun a => a.size = xs.size) rfl
  intro i a hi ha
  refine ⟨ite_eq_left (ha.symm ▸ hi : i < a.size), ?_⟩
  intro t ht
  change Except.ok (ForInStep.yield (a.set! i (v i a))) = Except.ok (ForInStep.yield t) at ht
  cases ht
  simpa using ha

private theorem repeatGuard {α : Type} (p : Prop) [Decidable p] (x y z : α) :
    (if p then if p then x else y else z) = if p then x else z := by
  split <;> simp_all

open Lean Meta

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

-- A negated word flag needs only ISZERO, even inside a selector branch.
theorem chooseZeroOne (x : Nat) : choose x (0 % 2^256) (1 % 2^256) = wiszero x := rfl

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
      if ty.isConstOf ``Bool || (ty.isAppOf ``Array && (val.getUsedConstants.contains ``Array.push || val.isAppOf `Adder.Surface.mapRange)) then
        return .done (body.instantiate1 val)
      -- The bound proof needs the value of a named range endpoint.
      if ty.isConstOf ``Nat && [``wand, ``wmod, ``wsub].any val.isAppOf &&
          body.getUsedConstants.contains ``ForIn.forIn then
        let id ← mkFreshFVarId
        let named := body.instantiate1 (.fvar id)
        if (named.find? fun r => r.isAppOfArity ``Std.Legacy.Range.mk 4 &&
            ((r.getArg! 0).containsFVar id || (r.getArg! 1).containsFVar id)).isSome then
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

theorem pushRange (n : Nat) (a : Array Nat) (f : Nat → Nat) :
    forIn (m := Id) [0:n] a (fun i xs => ForInStep.yield (xs.push (f i))) =
      (a.toList ++ tabulate f 0 n).toArray := by
  rw [forIn_id_turns]
  suffices ∀ k (xs : Array Nat), k ≤ n →
      loopId (fun r ys => ForInStep.yield (ys.push (f (n - min r n)))) k xs =
        (xs.toList ++ tabulate f (n-k) k).toArray by simpa using this n a (Nat.le_refl _)
  intro k
  induction k with
  | zero => intros; simp [loopId, tabulate]
  | succ k ih =>
    intro xs hk
    simp only [loopId, Nat.min_eq_left hk]
    rw [ih _ (by omega), tabulate,
      show n - (k+1) + 1 = n-k by omega]
    simp

/-- Convert a pure, non-breaking range to a countdown. The word
    subtraction is exact on every turn that actually runs. -/
theorem rangeFold (lo hi init : Nat) (f : Nat → Nat → Nat)
    (hl : lo ≤ hi) (hh : hi < 2^256) :
    forIn (m := Id) [lo:hi] init (fun i x => ForInStep.yield (f i x)) =
      iterate (wsub hi lo) init (fun r x => f (wsub hi r) x) := by
  have sub (r : Nat) (hr : r ≤ hi) : wsub hi r = hi - r := by
    unfold wsub
    rw [Nat.add_sub_assoc hr, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  rw [forIn_id_from, sub lo hl]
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
    forIn (m := Id) [lo:hi] init (fun i x => ForInStep.yield (f i x)) =
      uptoFrom hi 0 (wsub hi lo) (fun n => iterate n init (fun r x => f (wsub hi r) x)) := by
  rw [rangeFold lo hi init f hl hh, upto_eq _ _ _ (wsub_le hi lo hi hl (Nat.le_refl _) hh)]

theorem countCascade (n limit init : Nat) (f : Nat → Nat → Nat)
    (hn : n ≤ limit) (hh : limit < 2^256) :
    forIn (m := Id) [0:n] init (fun i x => ForInStep.yield (f i x)) =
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
  unless e.isAppOfArity ``ForIn.forIn 8 && (e.getArg! 0).isConstOf ``Id do return none
  let range := e.getArg! 5
  unless range.isAppOfArity ``Std.Legacy.Range.mk 4 do return none
  let lit (x : Expr) := x.nat? <|> x.rawNatLit?
  unless lit (range.getArg! 2) == some 1 do return none
  let (lo,hi,start,step) := (range.getArg! 0, range.getArg! 1, e.getArg! 6, e.appArg!)
  let nat := mkConst ``Nat
  if (e.getArg! 4).isAppOf ``Array && (e.getArg! 4).appArg!.isConstOf ``Nat && step.getUsedConstants.contains ``Array.push &&
      lit lo == some 0 && (lit hi).any (· ≤ 64) then
    return ← withLocalDeclD `i nat fun i => withLocalDeclD `xs (e.getArg! 4) fun xs => do
      let out ← withTransparency .all (boundedHead (mkApp2 step i xs))
      unless out.isAppOfArity ``ForInStep.yield 2 do return none
      let push ← withCanUnfoldPred (fun _ c => pure (c.name != ``Array.push)) (boundedHead out.appArg!)
      unless push.isAppOfArity ``Array.push 3 && push.appFn!.appArg! == xs &&
          !push.appArg!.containsFVar xs.fvarId! do return none
      let f ← mkLambdaFVars #[i] push.appArg!
      return some (← mkAppM ``pushRange #[hi,start,f])
  unless (e.getArg! 4).isConstOf ``Nat && step.getUsedConstants.contains ``keccakOf do return none
  let some f ← withLocalDeclD `i nat fun i => withLocalDeclD `s nat fun s => do
    let out ← withTransparency .all (boundedHead (mkApp2 step i s))
    unless out.isAppOfArity ``ForInStep.yield 2 do return none
    return some (← mkLambdaFVars #[i,s] out.appArg!)
    | return none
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

-- Do notation introduces join points. Push the final call argument
-- through leading lets before beta reduction can duplicate their values.
private def isJoin (n : Name) : Bool :=
  n.eraseMacroScopes == `__do_jp

def hasJoin (e : Expr) : Bool :=
  (e.find? fun x => x.isLet && isJoin x.letName!).isSome

mutual
private partial def applyInside (e cd : Expr) : Expr :=
  match e.consumeMData with
  | .letE n ty v body nd =>
    if ty.isForall && !isJoin n then applyInside (body.instantiate1 v) cd
    else
      let (ty,v) := specializeJoin n ty v
      .letE n ty v (applyInside body (cd.liftLooseBVars 0 1)) nd
  | fn => fn.beta #[cd]

-- Give the join its own Call parameter. Its body simplifies once and both
-- branches still call the same local function.
private partial def specializeJoin (n : Name) (ty v : Expr) : Expr × Expr :=
  if !isJoin n then (ty,v) else
  match ty, v.consumeMData with
  | .forallE a t u bi, .lam b t' k bi' =>
    let (u,k) := specializeJoin n u k
    (.forallE a t u bi, .lam b t' k bi')
  | _, _ =>
    if ty.isAppOf ``Surface.View then
      let call := mkConst ``Adder.Call
      (.forallE `cd call (mkApp (mkConst ``May [0]) (ty.appArg!.liftLooseBVars 0 1)) .default,
       .lam `cd call (applyInside (v.liftLooseBVars 0 1) (.bvar 0)) .default)
    else (ty,v)
end

def preserveLets (rhs : Expr) : MetaM Expr :=
  Meta.transform rhs (post := fun e => do
    let .letE n ty v body nd := e | return .continue
    if ty.isForall && !isJoin n then return .done (body.instantiate1 v)
    let (ty,v) := specializeJoin n ty v
    let t ← boundedHead (← inferType e)
    unless t.isForall && t.bindingDomain!.isConstOf ``Adder.Call do return .done (.letE n ty v body nd)
    return .done (.lam `cd (mkConst ``Adder.Call)
      (.letE n (ty.liftLooseBVars 0 1) (v.liftLooseBVars 0 1)
        (applyInside (body.liftLooseBVars 1 1) (.bvar 1)) nd) .default))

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
private theorem encodeSeq {α β : Type} (x : Surface.View α) (k : α → Surface.View Bool)
    (cd : Call) (pack : Bool → May β) :
    Except.bind (Core.seq x k cd) pack =
      Core.seq x (fun a c => Except.bind (k a c) pack) cd := by
  rw [Ap.coreSeq, Ap.coreSeq]
  cases x cd <;> rfl

private theorem encodeRet {β : Type} (b : Bool) (cd : Call) (pack : Bool → May β) :
    Except.bind ((Core.ret b : Surface.View Bool) cd) pack = pack b := by
  rw [Ap.coreRet]; rfl

/-- Normalize only the user definitions on paths to typed operations or
    eliminators. Leave the decoder, word operations and loops opaque. -/
def lowerValue (rhs : Expr) (inline : NameSet) (links : Array Name := #[]) (share : Bool := false) : MetaM (Expr × Expr) := do
  let env ← getEnv
  let mut rules : SimpTheorems := {}
  -- Offset the shared guard's extra branch without changing single-route code.
  if (ABI.routes.getState env).size > 1 then rules ← rules.addConst ``chooseZeroOne
  for lemma in [``ABI.selectWord, ``ABI.selectInt, ``IntN.flag, ``IntN.eqVal, ``IntN.ltVal,
      ``IntN.leVal, ``IntN.gtVal, ``IntN.geVal, ``Surface.View.runBind, ``Surface.View.runPure, ``Surface.View.runThrow,
      ``Surface.View.runRange, ``Surface.View.runIf, ``List.cons_append, ``List.nil_append, ``limbIf, ``limbGet, ``limbSet, ``limbReplicate, ``limbLiteral, ``List.map_cons, ``List.map_nil, ``natFlag, ``flagAnd, ``flagOr, ``flagNot, ``flagNe, ``addrLt, ``addrLe, ``addrGt, ``addrGe,
      ``Word256.flag, ``Word256.valIf, ``boolEq, ``boolLt, ``boolIf, ``addrFlag, ``fpFlag,
      ``Word256.leVal, ``Word256.geVal, ``Word256.gtVal, ``Word256.eqVal, ``bindIf, ``raiseBind, ``pure_bind, ``bind_assoc] do
    if adder.coreOnly.get (← getOptions) && [``Surface.View.runBind, ``Surface.View.runRange].contains lemma then continue
    rules ← rules.addConst lemma
  if adder.coreOnly.get (← getOptions) then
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
      if adder.coreOnly.get (← getOptions) && e.isAppOfArity ``Surface.foldRange 5 &&
          (e.getArg! 0).isConstOf ``Nat then
        let lo := e.getArg! 1
        let hi := e.getArg! 2
        if let some a := lo.nat? then
          if let some b := hi.nat? then
            if a ≤ b && b < 2^256 then
              let hl ← mkDecideProof (← mkAppM ``LE.le #[lo,hi])
              let hh ← mkDecideProof (← mkAppM ``LT.lt #[hi, mkNatLit (2^256)])
              let pr := mkApp6 (mkConst ``rangeFold) lo hi (e.getArg! 3) e.appArg! hl hh
              return .visit {expr := (← inferType pr).appArg!, proof? := some pr}
      if adder.coreOnly.get (← getOptions) && (n == ``Bind.bind || n == ``ForIn.forIn) then
        throwError "adder.coreOnly: forbidden legacy operation {n}"
      if e.isAppOfArity ``Core.req 4 && !(e.getArg! 2).isAppOf ``coreFlag then
        let h := mkApp2 (mkConst ``flagReq) (e.getArg! 2) e.appArg!
        return .visit {expr := (← inferType h).appArg!, proof? := some h}
      -- Distribute the consumer before erasing typed limbs. The size
      -- and payload then refer to the very same producer in each arm.
      if (`Adder.Surface).isPrefixOf n && e.isApp then
        for x in e.getAppArgs do
          if x.isAppOfArity ``_root_.ite 5 && (x.getArg! 0).isAppOf ``Array then
            let k ← withLocalDeclD `xs (x.getArg! 0) fun a =>
              mkLambdaFVars #[a] (e.replace fun y => if y == x then some a else none)
            let pr ← mkAppM ``caseChoice #[x.getArg! 1,x.getArg! 3,x.appArg!,k]
            return .visit {expr := (← inferType pr).appArg!, proof? := some pr}
      if e.isAppOfArity ``Inhabited.default 2 && (e.getArg! 0).isConstOf ``Nat then
        if ← withTransparency .all (isDefEq e (mkNatLit 0)) then
          return .done {expr := mkNatLit 0}
      if n == ``Surface.View || n.getPrefix == ``Surface.View.runOption || ((`Adder.Surface).isPrefixOf n && n.getString!.startsWith "inst") then
        return ← methods.pre e
      -- Expose checked arithmetic before simplifying its bind continuation.
      if n.getPrefix == ``Surface.Checked.Arithmetic || n == ``Surface.Checked.lift ||
          (e.getAppNumArgs == 6 && [``HAdd.hAdd, ``HSub.hSub, ``HMul.hMul, ``HDiv.hDiv, ``HMod.hMod].contains n &&
           (e.getArg! 2).isAppOf ``May) then
        let v ← withCanUnfoldPred (fun _ c => pure (c.name.getPrefix != `Adder.Surface.Checked ||
          c.name == ``Surface.Checked.lift || c.name.getString!.startsWith "inst")) (boundedHead e)
        if v != e then return .visit {expr := v}
      if n == `Adder.Surface.KeccakPart.parts && e.getAppNumArgs == 3 then
        let v ← withCanUnfoldPred (fun _ c => pure ((`Adder.Surface).isPrefixOf c.name)) (boundedHead e)
        if v != e then return .visit {expr := v}
      -- A pattern bind may leave the call outside both arms. Push it
      -- inside before lowering their ranges and failure continuations.
      if let some info ← getMatcherInfo? n then
        if info.numDiscrs == 1 && e.getAppNumArgs == info.numParams + info.altInfos.size + 3 &&
            (e.getArg! info.numParams).isLambda && (e.getArg! info.numParams).bindingBody!.isAppOf ``Surface.View then
          let i := info.numParams + 1
          let x := e.getArg! i
          let t ← inferType x
          if t.isAppOf ``Option && !x.isAppOf ``Option.some && !x.isAppOf ``Option.none then
            let f ← withLocalDeclD `v t fun v =>
              mkLambdaFVars #[v] (mkAppN e.getAppFn (e.appFn!.getAppArgs.set! i v))
            let pr ← mkAppM ``Surface.View.runOption #[x,f,e.appArg!]
            return .visit {expr := (← inferType pr).appArg!, proof? := some pr}
      -- Unfold only the packed-lane instances selected by the source.
      -- Ordinary Nat expressions retain Lean's arithmetic and its bounds checks.
      if e.getAppNumArgs == 6 && (e.getArg! 0).isConstOf ``Nat &&
          (e.getArg! 3).getUsedConstants.any (·.getPrefix == ``Surface.View) then
        let v ← withCanUnfoldPred (fun _ c => pure (c.name.getPrefix != `Adder)) (boundedHead e)
        if v != e then return .visit {expr := v}
      if share && !adder.coreOnly.get (← getOptions) && inline.contains n then
        if let some (.defnInfo d) := env.find? n then
          if d.type.getForallBody.isAppOf ``Surface.View && d.levelParams.isEmpty then
            return .visit {expr := (← preserveLets (← exposeFlags d.value)).beta e.getAppArgs}
      if inline.contains n || n == ``CallArray.get || n == ``CallArray.Reader.read || ((`Adder.Surface).isPrefixOf n && !plainFn.hasTag env n) || n == ``currentCall || n == ``hashTwo || n == ``Word256.read || n == ``IntN.read || n == `Adder.Bytes32.high18 ||
          n == `Adder.Prelude.BytesSlice.hash || n == `Adder.Prelude.BytesSlice.readByte then
        if let some b ← withTransparency .all (unfoldDefinition? e) then
          return .visit {expr := ← if share then exposeFlags b else pure b}
    methods.pre e
  let post : Simp.Simproc := fun e => do
    -- A polymorphic checked helper may leave the call applied to the
    -- entire choice, with the result type hidden behind a reducible alias.
    if e.isAppOfArity ``_root_.ite 6 && (e.getArg! 0).isAppOf ``Surface.View then
      let pr ← mkAppM ``Surface.View.runIf #[e.getArg! 1, e.getArg! 3, e.getArg! 4, e.appArg!]
      return .visit {expr := (← inferType pr).appArg!, proof? := some pr}
    -- Keep a digest outside the inner loop when a View bind becomes pure.
    if share && e.isAppOfArity ``Bind.bind 6 && (e.getArg! 4).isAppOfArity ``Pure.pure 4 &&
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
    if let some pr ← hashFold? e then
      return .done {expr := (← inferType pr).appArg!, proof? := some pr}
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
        let v ← withCanUnfoldPred (fun _ c => pure (c.name.getRoot != `Adder || c.name.getPrefix == ``Word256 || c.name.getPrefix == ``IntN ||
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
  -- After View.runRange and bindIf, the checked access is a guard at
  -- the head of a May turn. Expose let-bound aliases for the index and
  -- accumulator only in loops that contain an array-size guard.
  let (r, proof) ← if r.expr.getUsedConstants.contains ``ForIn.forIn &&
      r.expr.getUsedConstants.contains ``errorPayload then do
    let mut bounds : SimpTheorems := {}
    for thm in [``repeatGuard, ``boundedRead, ``boundedWrite, ``bindIf, ``raiseBind, ``pure_bind, ``bind_assoc, ``Surface.View.runPure] do
      bounds ← bounds.addConst thm
    let opts ← Simp.mkContext (config := {implicitDefEqProofs := false})
      (simpTheorems := #[bounds])
    let strip : Simp.Simproc := fun e => do
      if e.isAppOfArity ``ForIn.forIn 8 && e.getUsedConstants.contains ``errorPayload then
        let (s, _) ← Simp.main e opts {} methods
        return .done s
      return .continue
    let (s, _) ← Simp.main r.expr (← Simp.mkContext (config := {zeta := false, implicitDefEqProofs := false})) {} {pre := strip}
    pure (s, ← mkEqSymm (← mkEqTrans (← r.getProof) (← s.getProof)))
  else pure (r, ← mkEqSymm (← r.getProof))
  unless r.expr.getUsedConstants.contains ``Array.replicate do return (r.expr,proof)
  let (g,_) ← Simp.main r.expr (← Simp.mkContext (config := {zeta := false, implicitDefEqProofs := false})) {} {post := guardPost}
  return (g.expr, ← mkEqTrans (← mkEqSymm (← g.getProof)) proof)

def needsLower (env : Environment) (n : Name) : Bool :=
  [``Adder.U256, ``Adder.IntN, ``Adder.I256, ``Adder.I128, ``Adder.Bytes32, ``Adder.Word256, ``Adder.Address, ``Adder.Fp,
   ``Adder.Surface.View, ``Adder.ChainCtx, ``Adder.CallCtx, ``Bool.and, ``Bool.or, ``Bool.toNat, ``Option.some].contains n ||
  (`Adder.Surface).isPrefixOf n || (n != ``Option && variant env n)

end Adder.Read
