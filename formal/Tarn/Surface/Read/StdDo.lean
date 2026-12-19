/- Proved normalization for Lean do terms, before the ordinary Core reader.
   Keep range iteration opaque, including at literal trip counts. -/
import Tarn.Surface.StdDo
import Tarn.Surface.CoreRead

namespace Tarn.Read.StdDo
open Surface Surface.StdDo

variable {α β γ σ τ : Type}

theorem bind (x : Action α) (k : α → Action β) :
    run (x >>= k) = Core.seq (run x) (fun a => run (k a)) := rfl

-- A View helper is already definitionally an Action. Lean inserts no lift.
theorem runView (x : View α) : run x = x := rfl

theorem bindView (x : View α) (k : α → Action β) :
    run (Bind.bind (m := Action) x k) = Core.seq x (fun a => run (k a)) := rfl

theorem pureView (a : α) : run (pure a) = Core.ret a := rfl

theorem fstMk (a : α) (b : β) : (a, b).1 = a := rfl
theorem sndMk (a : α) (b : β) : (a, b).2 = b := rfl
theorem mfstMk (a : α) (b : β) : (MProd.mk a b).1 = a := rfl
theorem msndMk (a : α) (b : β) : (MProd.mk a b).2 = b := rfl

-- Nat comparisons such as Nat.beq recurse on their arguments. Keep them in a
-- Core branch so the reader sees the equality before Bool.toNat unfolds.
theorem retBool (b : Bool) :
    (Core.ret b : View Bool) = Core.branch (b = true) (Core.ret true) (Core.ret false) := by
  unfold Core.branch
  cases b <;> rfl

theorem lift (x : May α) : run (liftM x) = Core.call x := rfl

theorem liftView (x : View α) : run (liftM x) = x := rfl

theorem fail (e : List Nat) : run (throw e : Action α) = Core.fail e := rfl

theorem branch (p : Prop) [Decidable p] (x y : Action α) :
    run (if p then x else y) = Core.branch p (run x) (run y) := by
  unfold Core.branch
  split <;> rfl

theorem guard (b : Bool) (e : List Nat) (y : View α) :
    Core.branch (!b) (Core.fail e) y = Core.seq (Core.req b e) (fun _ => y) := by
  funext cd
  rw [Ap.coreBranch, Ap.coreSeq, Ap.coreReq, Ap.coreFail]
  split <;> rfl

theorem seqRet (a : α) (k : α → View β) : Core.seq (Core.ret a) k = k a := by
  funext cd
  rw [Ap.coreSeq, Ap.coreRet]
  rfl

theorem seqFail (e : List Nat) (k : α → View β) : Core.seq (Core.fail e) k = Core.fail e := by
  funext cd
  rw [Ap.coreSeq, Ap.coreFail, Ap.coreFail]
  rfl

theorem assoc (x : View α) (k : α → View β) (l : β → View γ) :
    Core.seq (Core.seq x k) l = Core.seq x (fun a => Core.seq (k a) l) := by
  funext cd
  simp only [Ap.coreSeq]
  cases x cd <;> rfl

-- Preserve the single continuation shared by two updates. Applying the
-- continuation to each arm independently can duplicate whole loops.
theorem joinView (p : Prop) [Decidable p] (x y : α) (k : α → Action β) :
    run (if p then k x else k y) =
      Core.seq (Core.branch p (Core.ret x) (Core.ret y)) (fun t => run (k t)) := by
  unfold Core.branch
  split <;> rw [seqRet]

theorem joinMay (p : Prop) [Decidable p] (x y : α) (k : α → May β) :
    (if p then k x else k y) = ((if p then pure x else pure y) >>= k) := by
  split <;> rfl

theorem joinArray (p : Prop) [Decidable p] (x y : Array α) (k : Array α → May β) :
    (if p then k x else k y) = (let t := if p then x else y; k t) := by
  split <;> rfl

theorem callBind (x : May α) (k : α → May β) :
    (Core.call (x >>= k) : View β) = Core.seq (Core.call x) (fun a => Core.call (k a)) := by
  funext cd
  simp only [Ap.coreSeq, Ap.coreCall]
  rfl

theorem finishSeq (pack : σ → τ) (x : View α) (k : α → View (ForInStep σ)) :
    finish pack (Core.seq x k) = Core.seq x (fun a => finish pack (k a)) := by
  unfold finish
  rw [assoc]

theorem finishBranch (pack : σ → τ) (p : Prop) [Decidable p] (x y : View (ForInStep σ)) :
    finish pack (Core.branch p x y) = Core.branch p (finish pack x) (finish pack y) := by
  unfold Core.branch
  split <;> rfl

theorem finishDone (pack : σ → τ) (s : σ) :
    finish pack (Core.ret (.done s)) = Core.ret (.brk (pack s)) := by
  unfold finish
  rw [seqRet]

theorem finishYield (pack : σ → τ) (s : σ) :
    finish pack (Core.ret (.yield s)) = Core.ret (.cont (pack s)) := by
  unfold finish
  rw [seqRet]

theorem finishFail (pack : σ → τ) (e : List Nat) :
    finish pack (Core.fail e) = Core.fail e := by unfold finish; rw [seqFail]

-- Keep the mathematical Nat index for unbounded endpoints. When the stop
-- fits a word, the proof below licenses wrapping EVM arithmetic even when
-- the downstream reader cannot infer a stride-dependent bound on i.
def indexed (r : Std.Legacy.Range) (s : σ) (f : Nat → σ → View (Core.LoopStep σ)) : View σ :=
  Core.forLoop r.size s (fun i => f (r.start + i * r.step))

private theorem turnsCongr (f g : Nat → σ → May (ForInStep σ)) (limit : Nat)
    (eq : ∀ i, 0 < i → i ≤ limit → ∀ t, f i t = g i t) :
    ∀ n, n ≤ limit → ∀ s, loopExc f n s = loopExc g n s
  | 0, _, _ => rfl
  | n+1, h, s => by
    rw [loopExc, loopExc, eq _ (Nat.succ_pos _) h]
    cases g (n+1) s with
    | error => rfl
    | ok step =>
      cases step with
      | done => rfl
      | yield y => exact turnsCongr f g limit eq n (Nat.le_of_succ_le h) y

theorem wordIndex (r : Std.Legacy.Range) (s : σ) (f : Nat → σ → View (Core.LoopStep σ))
    (bound : r.stop ≤ 2^256) :
    indexed r s f = Core.forLoop r.size s (fun i => f (wadd r.start (wmul i r.step))) := by
  funext cd
  rw [indexed, Ap.coreLoop, Ap.coreLoop]
  refine turnsCongr _ _ r.size ?_ _ (Nat.le_refl _) _
  intro i pos hi t
  have h : r.size - min i r.size < r.size := by
    rw [Nat.min_eq_left hi]
    exact Nat.sub_lt (Nat.lt_of_lt_of_le pos hi) pos
  generalize r.size - min i r.size = j at *
  unfold Std.Legacy.Range.size at h
  have hh := Nat.le_trans (Nat.mul_le_mul_right r.step (Nat.succ_le_of_lt h))
    (Nat.div_mul_le_self _ _)
  rw [Nat.succ_mul] at hh
  have lt := Nat.lt_of_add_lt_add_right (Nat.lt_of_le_of_lt hh
    (Nat.sub_lt (Nat.lt_of_lt_of_le r.step_pos (Nat.le_add_left _ _)) Nat.zero_lt_one))
  have h₁ := Nat.lt_of_lt_of_le (Nat.lt_sub_iff_add_lt.mp lt) bound
  rw [Nat.add_comm] at h₁
  have h₂ := Nat.lt_of_le_of_lt (Nat.le_add_left _ _) h₁
  simp only [wmul, wadd, Nat.mod_eq_of_lt h₂, Nat.mod_eq_of_lt h₁]

theorem mulOne (i : Nat) : wmul i 1 = i % 2^256 := by simp [wmul]

theorem addMod (a i : Nat) : wadd a (i % 2^256) = wadd a i := by
  unfold wadd
  rw [Nat.add_mod_mod]

theorem forRange (r : Std.Legacy.Range) (s : σ) (f : Nat → σ → Action (ForInStep σ)) :
    run (forIn r s f) = indexed r s (fun i t =>
      finish id (run (f i t))) := rfl

-- A continuation following a loop observes only its decoded state. Lean's
-- legacy elaborator orders mutable variables by name, not declaration.
theorem transport (pack : σ → τ) (unpack : τ → σ) (inv : ∀ s, unpack (pack s) = s)
    (r : Std.Legacy.Range) (s : σ) (f : Nat → σ → Action (ForInStep σ)) (k : σ → View γ) :
    Core.seq (run (forIn r s f)) k =
    Core.seq (indexed r (pack s) (fun i t =>
      finish pack (run (f i (unpack t)))))
      (fun t => k (unpack t)) := by
  funext cd
  rw [forRange, indexed, indexed, Ap.coreSeq, Ap.coreSeq, Ap.coreLoop, Ap.coreLoop]
  symm
  refine loopExc_link pack _ _ ?_ _ _ (fun s => by rw [inv]) _ s
  intro i t
  simp only [inv, finish, Ap.coreSeq, Ap.coreRet]
  cases run (f (r.start + (r.size - min i r.size) * r.step) t) cd with
  | error => rfl
  | ok step => cases step <;> rfl

theorem splitOption (o : Option α) (k : Option α → Action β) :
    run (k o) = Core.caseOption o (run (k none)) (fun v => run (k (some v))) := by
  cases o <;> unfold Core.caseOption <;> rfl

theorem expect (o : Option α) (e : List Nat) (k : α → View β) :
    Core.caseOption o (Core.fail e) k = Core.seq (Core.expect o e) k := by
  cases o <;> unfold Core.caseOption Core.expect
  · unfold Core.seq Core.fail; rfl
  · unfold Core.seq; rfl

open scoped Surface.StdDo.Explicit in
theorem rangeMay (r : Std.Legacy.Range) (s : σ) (f : Nat → σ → May (ForInStep σ)) :
    forIn r s f = Core.rangeMay r.size s (fun i t => let idx := Explicit.index r i; f idx t) := rfl

open scoped Surface.StdDo.Explicit in
theorem rangeId (r : Std.Legacy.Range) (s : σ) (f : Nat → σ → Id (ForInStep σ)) :
    forIn r s f = Core.rangePure r.size s (fun i t => let idx := Explicit.index r i; f idx t) := rfl

theorem indexUnit (a b i : Nat) :
    Explicit.index [a:b] i = b - min i ([a:b] : Std.Legacy.Range).size := by
  simp [Explicit.index]

theorem indexStride (r : Std.Legacy.Range) (i : Nat) (h : r.step ≠ 1) :
    Explicit.index r i = r.start + (r.size - min i r.size) * r.step := by
  simp [Explicit.index, h]

-- A low-level turn takes a countdown including, at the type level, zero.
-- A bound on the one-past-end index suffices even for that unused input.
theorem indexStrideWord (r : Std.Legacy.Range) (i : Nat) (h : r.step ≠ 1)
    (bound : r.start + r.size * r.step < 2^256) :
    Explicit.index r i = wadd r.start (wmul (r.size - min i r.size) r.step) := by
  have h₁ := Nat.lt_of_le_of_lt (Nat.add_le_add_left
    (Nat.mul_le_mul_right r.step (Nat.sub_le r.size (min i r.size))) r.start) bound
  have h₂ := Nat.lt_of_le_of_lt (Nat.le_add_left _ _) h₁
  simp only [indexStride _ _ h, wmul, wadd, Nat.mod_eq_of_lt h₂, Nat.mod_eq_of_lt h₁]

theorem sizeOffset (a b : Nat) : ([a:b] : Std.Legacy.Range).size = b - a := by
  simp [Std.Legacy.Range.size]

theorem sizeStride (a b step : Nat) (h : 0 < step) :
    (Std.Legacy.Range.mk a b step h).size = (b - a + step - 1) / step := rfl

theorem sizeRange (n : Nat) : ([0:n] : Std.Legacy.Range).size = n := by
  simp [Std.Legacy.Range.size]

theorem getFin (xs : Array α) (i : Fin n) : xs[i] = xs[i.val] := rfl

theorem getUSize (xs : Array α) (i : USize) : xs[i] = xs[i.toNat] := rfl

theorem getArray [Inhabited α] (xs : Array α) (i : Nat) :
    (Core.call xs[i] : View α) = Core.arrGet xs i := by
  funext cd
  rw [Ap.coreCall, Ap.coreGet]
  simp only [getElem]
  split
  · rename_i h
    rw [getElem!_pos xs i h]
    rfl
  · rfl

theorem setArray (xs : MemArray α) (i : Nat) (v : α) :
    (Core.call (xs.set i v) : View (MemArray α)) = Core.arrSet xs i v := by
  funext cd
  rw [Ap.coreCall, Ap.coreSet]
  unfold MemArray.set Checked.set
  split <;> rfl

theorem indexCancel (i n : Nat) : n - (n - min i n) = min i n :=
  Nat.sub_sub_self (Nat.min_le_right i n)

open scoped Surface.StdDo.Explicit in
theorem transportMay (pack : σ → τ) (unpack : τ → σ) (inv : ∀ s, unpack (pack s) = s)
    (r : Std.Legacy.Range) (s : σ) (f : Nat → σ → May (ForInStep σ)) (k : σ → May γ) :
    (forIn r s f >>= k) =
    (Core.rangeMay r.size (pack s) (fun i t => encTurn pack (f (Explicit.index r i) (unpack t)))
      >>= fun t => k (unpack t)) := by
  symm
  rw [rangeMay]
  exact loopExc_link pack _ _ (fun i s => by simp only [inv]) _ _ (fun s => by rw [inv]) _ s

def mapStep (pack : σ → τ) : ForInStep σ → ForInStep τ
  | .done s => .done (pack s)
  | .yield s => .yield (pack s)

open scoped Surface.StdDo.Explicit in
theorem transportId (pack : σ → τ) (unpack : τ → σ) (inv : ∀ s, unpack (pack s) = s)
    (r : Std.Legacy.Range) (s : σ) (f : Nat → σ → Id (ForInStep σ)) (k : σ → Id γ) :
    (forIn r s f >>= k) =
    (Core.rangePure r.size (pack s) (fun i t => mapStep pack (f (Explicit.index r i) (unpack t)))
      >>= fun t => k (unpack t)) := by
  let step := fun i => f (Explicit.index r i)
  let encoded := fun i t => mapStep pack (step i (unpack t))
  have link (n : Nat) (x : σ) : loopId encoded n (pack x) = pack (loopId step n x) := by
    induction n generalizing x with
    | zero => rfl
    | succ n ih =>
      rw [loopId, loopId, show encoded (n+1) (pack x) = mapStep pack (step (n+1) x) by
        simp only [encoded, inv]]
      cases step (n+1) x with
      | done => rfl
      | yield y => exact ih y
  change k (loopId step r.size s) = k (unpack (loopId encoded r.size (pack s)))
  rw [link, inv]

theorem encBind (pack : σ → τ) (x : May α) (k : α → May (ForInStep σ)) :
    encTurn pack (x >>= k) = (x >>= fun a => encTurn pack (k a)) := by cases x <;> rfl

theorem encPure (pack : σ → τ) (step : ForInStep σ) :
    encTurn pack (pure step) = pure (mapStep pack step) := by cases step <;> rfl

theorem encFail (pack : σ → τ) (e : List Nat) :
    encTurn pack (throw e) = throw e := rfl

theorem encBranch (pack : σ → τ) (p : Prop) [Decidable p] (x y : May (ForInStep σ)) :
    encTurn pack (if p then x else y) = if p then encTurn pack x else encTurn pack y := by
  split <;> rfl

theorem mapBranch (pack : σ → τ) (p : Prop) [Decidable p] (x y : Id (ForInStep σ)) :
    mapStep pack (if p then x else y) = if p then mapStep pack x else mapStep pack y := by
  split <;> rfl

theorem mapBind (pack : σ → τ) (x : Id α) (k : α → Id (ForInStep σ)) :
    mapStep pack (Bind.bind (m := Id) x k) =
      Bind.bind (m := Id) x (fun a => pure (mapStep pack (k a))) := rfl

theorem mapPure (pack : σ → τ) (s : ForInStep σ) :
    mapStep pack (pure (f := Id) s) = mapStep pack s := rfl

open Lean Meta Elab Command

-- Only the right spine created by the elaborator is part of the encoding.
-- A mutable variable can itself contain an ordinary pair.
private def repack? (e : Expr) (start : Nat) : MetaM (Option Expr) := do
  let view := e.isAppOfArity ``Core.seq 6
  unless view || e.isAppOfArity ``Bind.bind 6 do return none
  let lhs := e.getArg! 4
  if view && !lhs.isAppOfArity ``run 2 then return none
  let loop := if view then lhs.appArg! else lhs
  unless loop.isAppOfArity ``ForIn.forIn 8 do return none
  let inst := loop.getArg! 3
  let rule ← if view && inst.isConstOf ``Surface.StdDo.range then pure ``transport
    else if inst.isConstOf ``Explicit.rangeMay then pure ``transportMay
    else if inst.isConstOf ``Explicit.rangeId then pure ``transportId
    else return none
  let s := loop.getArg! 6

  let mut t := s
  let mut fields := #[]
  while t.isAppOfArity ``MProd.mk 4 do
    fields := fields.push (t.getArg! 2)
    t := t.appArg!
  if fields.isEmpty then return none
  fields := fields.push t
  let ctx ← getLCtx
  -- A nested loop rebinds the same variables in MProd order. Look up
  -- their first local binding to recover the outer declaration order.
  -- After a preceding loop the initializer can be a projection. Recover
  -- its name from the unpacking lets in the turn (fst, tail, fst, ...).
  -- This is a layout heuristic only. The inverse proof is independent of
  -- the chosen permutation and is checked for each application.
  let mut names := #[]
  let mut body := loop.appArg!.getLambdaBody.consumeMData
  while body.isLet && names.size < 2 * fields.size - 2 do
    names := names.push body.letName!
    body := body.letBody!.consumeMData
  let rank := fun (i : Nat) => Id.run do
    let x := fields[i]!
    let name := if x.isFVar then (ctx.get! x.fvarId!).userName
      else names[min (2*i) (2*fields.size-3)]?.getD .anonymous
    for d in ctx do
      if d.index >= start && d.userName == name then return d.index
    return ctx.numIndices
  let order := (Array.range fields.size).insertionSort (fun i j => rank i < rank j)
  let ty := loop.getArg! 4
  let (pack,target,inv) ← withLocalDeclD `s ty fun v => do
    let mut parts := #[]
    let mut tail := v
    for _ in [1:fields.size] do
      parts := parts.push (← mkAppM ``MProd.fst #[tail])
      tail ← mkAppM ``MProd.snd #[tail]
    parts := parts.push tail
    let (tuple,target) ← mkProdMkN (order.map (parts[·]!)) .zero
    return (← mkLambdaFVars #[v] tuple, target, ← mkLambdaFVars #[v] (← mkEqRefl v))
  let unpack ← withLocalDeclD `t target fun v => do
    let mut parts := fields
    let mut tail := v
    for i in order.pop do
      parts := parts.set! i (← mkAppM ``Prod.fst #[tail])
      tail ← mkAppM ``Prod.snd #[tail]
    parts := parts.set! order.back! tail
    let mut out := parts.back!
    for a in parts.pop.reverse do out ← mkAppM ``MProd.mk #[a,out]
    mkLambdaFVars #[v] out
  return some (← mkAppM rule #[pack, unpack, inv, loop.getArg! 5, s, loop.appArg!, e.appArg!])

private def rewriteProof (pf : Expr) : MetaM Simp.Step := do
  return .visit {expr := (← inferType pf).appArg!, proof? := some pf}

private def join? (x : Expr) (view : Bool) : MetaM (Option Expr) := do
  let .letE _ ty value body _ := x | return none
  unless value.isLambda && value.bindingBody!.isLambda do return none
  withLocalDeclD `jp ty fun jp => do
    let b := (body.instantiate1 jp).consumeMData
    unless b.isAppOfArity ``_root_.ite 5 do return none
    let left ← zetaReduce (b.getArg! 3) (zetaDelta := false)
    let right ← zetaReduce b.appArg! (zetaDelta := false)
    let n := left.getAppNumArgs
    unless n ≥ 2 && left.getAppFn == jp && right.getAppFn == jp &&
        n == right.getAppNumArgs && left.getArg! 0 == right.getArg! 0 do return none
    let xs := left.getAppArgs.extract 1 n
    let ys := right.getAppArgs.extract 1 n
    if (xs ++ ys).any (·.containsFVar jp.fvarId!) then return none
    if !view && !(← inferType b).isAppOf ``May then return none
    let k := value.beta #[left.getArg! 0]
    let p := b.getArg! 1
    if n == 2 then
      let a ← inferType xs[0]!
      let th := if view then ``joinView else if a.isAppOf ``Array then
        ``joinArray else ``joinMay
      return some (← mkAppM th #[p, xs[0]!, ys[0]!, k])
    -- Curried join points pass the changed variables separately. Pack the
    -- arguments into a single product so the reader retains one continuation.
    let (l, state) ← mkProdMkN xs .zero
    let (r, _) ← mkProdMkN ys .zero
    let cont ← withLocalDeclD `s state fun s => do
      let mut args := #[]
      let mut tail := s
      for _ in [1:xs.size] do
        args := args.push (← mkAppM ``Prod.fst #[tail])
        tail ← mkAppM ``Prod.snd #[tail]
      mkLambdaFVars #[s] (k.beta (args.push tail))
    return some (← mkAppM (if view then ``joinView else ``joinMay) #[p, l, r, cont])

-- A literal used for mutable scratch storage needs an allocation. The
-- kernel checks the conversion from the list literal to the initialized buffer.
private def scratch? (v : Expr) : MetaM (Option Expr) := do
  unless v.isAppOfArity ``List.toArray 2 do return none
  let mut xs := v.appArg!
  unless xs.isAppOfArity ``List.cons 3 do return none
  let first := xs.getArg! 1
  let mut rest := #[]
  xs := xs.appArg!
  while xs.isAppOfArity ``List.cons 3 do
    rest := rest.push (xs.getArg! 1)
    xs := xs.appArg!
  unless xs.isAppOf ``List.nil do return none
  let mut a ← mkAppM ``Array.replicate #[mkNatLit (rest.size + 1), first]
  for x in rest, i in [1:rest.size+1] do
    a ← mkAppM ``Array.set! #[a, mkNatLit i, x]
  return some a

/-- Zeta and beta reduce the elaborator's local join points. Rewrite a
    legacy loop before simplifying its children so that its continuation
    can be transported together with the accumulator. -/
def normalize (v : Expr) : MetaM Simp.Result := do
  let start := (← getLCtx).numIndices
  let mut rules : SimpTheorems := {}
  for th in [``bind, ``bindView, ``indexUnit, ``rangeMay, ``rangeId, ``forRange, ``pureView,
      ``lift, ``liftView, ``fail, ``branch] do
    rules ← rules.addConst th (post := false)
  for th in [``runView, ``guard, ``seqRet, ``seqFail, ``assoc, ``callBind,
      ``finishSeq, ``finishBranch, ``finishFail, ``finishDone, ``finishYield,
      ``encBind, ``encPure, ``encFail, ``encBranch, ``mapBranch, ``mapBind, ``mapPure, ``mapStep.eq_1, ``mapStep.eq_2,
      ``mulOne, ``addMod, ``expect, ``id_eq, ``Explicit.index.eq_def, ``indexCancel,
      ``sizeRange, ``sizeOffset, ``sizeStride, ``Nat.sub_zero, ``Nat.add_sub_cancel, ``Nat.div_one,
      ``Nat.mul_one, ``Nat.zero_add,
      ``fstMk, ``sndMk, ``mfstMk, ``msndMk,
      ``getFin, ``getUSize, ``getArray, ``setArray] do
    rules ← rules.addConst th
  let ctx ← Simp.mkContext (config := {zeta := false, implicitDefEqProofs := false}) (simpTheorems := #[rules])
  let methods := Simp.mkDefaultMethodsCore #[]
  let source := v.getUsedConstants
  let legacy := source.contains ``MProd
  let pre : Simp.Simproc := fun e => do
    -- The reader recognizes min remaining count by the count atom.
    -- Give closed ranges the same numeral in the loop and its index.
    if !source.contains ``run && e.isAppOfArity ``Std.Legacy.Range.size 1 then
      let r := e.appArg!
      if r.isAppOfArity ``Std.Legacy.Range.mk 4 then
        if let (some a, some b, some step) := ((r.getArg! 0).nat?, (r.getArg! 1).nat?, (r.getArg! 2).nat?) then
          return .visit {expr := mkNatLit ((b - a + step - 1) / step)}
    if e.isAppOfArity ``Explicit.index 2 then
      let r := e.getArg! 0
      if r.isAppOfArity ``Std.Legacy.Range.mk 4 && (r.getArg! 2).nat?.any (· != 1) then
        if let some a := (r.getArg! 0).nat? then
          if let some b := (r.getArg! 1).nat? then
            if max a b + (r.getArg! 2).nat?.getD 0 < 2^256 then
              let lemma := mkAppN (mkConst ``indexStrideWord) e.getAppArgs
              let lemma := mkApp lemma (← mkDecideProof (← inferType lemma).bindingDomain!)
              return ← rewriteProof (mkApp lemma (← mkDecideProof (← inferType lemma).bindingDomain!))
        let lemma := mkAppN (mkConst ``indexStride) e.getAppArgs
        return ← rewriteProof (mkApp lemma (← mkDecideProof (← inferType lemma).bindingDomain!))
    if e.isAppOfArity ``indexed 4 then
      let r := e.getArg! 1
      if r.isAppOfArity ``Std.Legacy.Range.mk 4 && !((r.getArg! 0).nat? == some 0 && (r.getArg! 2).nat? == some 1) then
        let stop ← whnf (r.getArg! 1)
        if stop.nat?.any (· ≤ 2^256) then
          let lemma := mkAppN (mkConst ``wordIndex) e.getAppArgs
          let h ← mkDecideProof (← inferType lemma).bindingDomain!
          return ← rewriteProof (mkApp lemma h)
      return ← rewriteProof (mkAppN (mkConst ``indexed.eq_def) e.getAppArgs)
    if let .letE _ ty val body _ := e then
      if !source.contains ``run && val.isLambda then
        if let some pf ← join? e false then return ← rewriteProof pf
      if val.isAppOf ``Explicit.index then
        let used := body.getUsedConstants
        if !(used.contains ``ForIn.forIn || used.contains ``_root_.ite &&
            (used.contains ``Array.set! || used.contains ``throw)) then
          return .visit {expr := body.instantiate1 val}
      if ty.isConstOf ``Bool || val.isLambda || (!legacy && val.isFVar) ||
          [``Prod.fst, ``Prod.snd, ``MProd.fst, ``MProd.snd, ``Prod.mk, ``List.toArray].any val.isAppOf ||
          (ty.isAppOf ``Array && (val.isAppOf ``Surface.mapRange || val.getUsedConstants.contains ``Array.push)) then
        return .visit {expr := body.instantiate1 val}
    -- The Core reader needs literal constants and exposed Boolean guards.
    if let .const c _ := e then
      let env ← getEnv
      if Surface.Forward.pureHelpers.hasTag env c then
        if let some (.defnInfo d) := env.find? c then
          if d.type.isConstOf ``Nat && d.value.nat?.isSome then return .visit {expr := d.value}
    if let some pf ← repack? e start then return ← rewriteProof pf
    if e.isAppOfArity ``mapStep 4 && e.appArg!.isAppOfArity ``_root_.ite 5 then
      let x := e.appArg!
      return ← rewriteProof (← mkAppM ``mapBranch #[e.getArg! 2, x.getArg! 1, x.getArg! 3, x.getArg! 4])
    if e.isAppOfArity ``run 2 then
      let x := e.appArg!
      if let some pf ← join? x true then return ← rewriteProof pf
      if x.getAppNumArgs ≥ 2 && x.getAppFn.constName?.any (·.getPrefix == `Tarn.Core) &&
          (x.getArg! 0).isConstOf ``Action then
        let inst ← synthInstance (mkApp (mkConst ``MonadTarn) (mkConst ``View))
        return .visit {expr := mkAppN x.getAppFn ((x.getAppArgs.set! 0 (mkConst ``View)).set! 1 inst)}
      if x.isAppOfArity ``Bind.bind 6 && (x.getArg! 0).isConstOf ``Action then
        return ← rewriteProof (← mkAppM ``bind #[x.getArg! 4, x.getArg! 5])
      if x.isAppOfArity ``_root_.ite 5 then
        return ← rewriteProof (← mkAppM ``branch #[x.getArg! 1, x.getArg! 3, x.getArg! 4])
      if let some m ← matchMatcherApp? x then
        if let some b ← reduceRecMatcher? x then return .visit {expr := mkApp e.appFn! b}
        if let #[d] := m.discrs then
          let ty ← inferType d
          if ty.isAppOf ``Option then
            let k ← withLocalDeclD `o ty fun v => mkLambdaFVars #[v] {m with discrs := #[v]}.toExpr
            return ← rewriteProof (← mkAppM ``splitOption #[d,k])
      if !x.isLet && (← inferType x).isAppOf ``View then return .visit {expr := x}
    if e.isAppOfArity ``Core.ret 4 && (e.getArg! 0).isConstOf ``View &&
        (e.getArg! 2).isConstOf ``Bool then
      let b := (e.getArg! 3).consumeMData
      let isNatCmp ← if b.isAppOfArity ``Nat.beq 2 || b.isAppOfArity ``Nat.ble 2 || b.isAppOfArity ``Nat.blt 2 then
          pure true
        else if b.isAppOfArity ``BEq.beq 4 || b.isAppOfArity ``bne 4 then
          pure ((← whnf (b.getArg! 0)).isConstOf ``Nat)
        else pure false
      if isNatCmp then
        return ← rewriteProof (mkApp (mkConst ``retBool) b)
    -- Float shared computations out of the wrappers by conversion. Reduce
    -- aliases, tuple projections and join points without duplicating a call
    -- such as closeEnough in the condition and both loop exits.
    if (e.isAppOfArity ``run 2 || e.isAppOfArity ``finish 4 ||
        e.isAppOfArity ``mapStep 4 || e.isAppOfArity ``encTurn 4) && e.appArg!.isLet then
      let .letE n ty val body nd := e.appArg! | unreachable!
      if val.isAppOf ``List.toArray && body.getUsedConstants.contains ``MemArray.set then
        if let some a ← scratch? val then
          return .visit {expr := .letE n ty a (mkApp e.appFn! body) nd}
      if ty.isConstOf ``Bool then return .visit {expr := mkApp e.appFn! (body.instantiate1 val)}
      if (legacy && !val.isLambda) || val.isApp &&
          ![``OfNat.ofNat, ``Prod.fst, ``Prod.snd, ``MProd.fst, ``MProd.snd].any val.isAppOf then
        return .visit {expr := .letE n ty val (mkApp e.appFn! body) nd}
      return .visit {expr := mkApp e.appFn! (body.instantiate1 val)}
    -- Expose the instance projection by conversion. Stop at May binds
    -- and scalar operations so callBind sequences failures left to right.
    if e.getAppNumArgs == 6 && ((e.getArg! 2).isAppOf ``May || (e.getArg! 2).isAppOf ``Action) &&
        [``HAdd.hAdd, ``HSub.hSub, ``HMul.hMul, ``HDiv.hDiv, ``HMod.hMod].any e.isAppOf then
      let b ← withCanUnfoldPred (fun _ c => pure (c.name != ``Bind.bind && c.name != ``liftM &&
        c.name.getPrefix != ``Checked.Arithmetic)) (limited .default (whnf e))
      if b != e then return .visit {expr := b}
    methods.pre e
  -- The range reader identifies the countdown by its binding. Give
  -- computed bounds one name shared by the range and its min expression.
  let (result, _) ← Simp.main v ctx {} {methods with pre}
  let expr ← Meta.transform result.expr (post := fun e => do
    if e.isAppOfArity ``Core.rangeMay 4 || e.isAppOfArity ``Core.rangePure 4 then
      let count := e.getArg! 1
      if count.nat?.isNone then
        let out ← withLocalDeclD `count (mkConst ``Nat) fun n => do
          let step := e.appArg!.replace fun x => if x == count then some n else none
          let body := mkApp3 e.appFn!.appFn!.appFn! n (e.getArg! 2) step
          return Expr.letE `count (mkConst ``Nat) count (body.abstract #[n]) true
        return .done out
    return .continue)
  let result := {result with expr}
  let used := result.expr.getUsedConstants
  if source.contains ``run && (used.contains ``GetElem.getElem || used.contains ``GetElem?.getElem!) then
    throwError "Tarn: expected a checked array read, use let x ← xs[i] with a Nat index"
  let residual := [``run, ``finish, ``ForIn.forIn].filter used.contains
  if !residual.isEmpty then
    let sampleRef ← IO.mkRef (none : Option MessageData)
    Meta.forEachExpr result.expr fun e => do
      if (← sampleRef.get).isNone && residual.any e.isAppOf then
        sampleRef.set (some (← addMessageContext m!"{e}"))
    let detail := match ← sampleRef.get with
      | some msg => m!"\nremaining term:\n{msg}"
      | none => m!""
    throwError "Tarn: could not normalize this do action to Core (remaining: {residual}){detail}"
  return result

-- Normalize the focused do expression in a specification or equivalence proof.
open Elab.Tactic in
elab "tarn_normalize" : conv => do
  let r ← normalize (← Conv.getLhs)
  Conv.updateLhs r.expr (← r.getProof)

-- Each source equation is checked once and can also be used before vcgen.
def equation (n : Name) : CommandElabM Name := do
  let name := n ++ `stdCore
  if (← getEnv).contains name then return name
  let .defnInfo d ← getConstInfo n | throwError "expected a definition"
  let (type, value) ← liftTermElabM do
    let result ← try
      normalize d.value
    catch e =>
      throwError "in '{n}': {e.toMessageData}"
    let type ← mkEq (mkConst n (d.levelParams.map mkLevelParam)) result.expr
    return (type, ← result.getProof)
  liftCoreM <| addDecl (.thmDecl {name, levelParams := d.levelParams, type, value})
  return name

end Tarn.Read.StdDo
