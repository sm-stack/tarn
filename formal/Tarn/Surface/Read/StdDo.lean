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

theorem forRange (r : Std.Legacy.Range) (s : σ) (f : Nat → σ → Action (ForInStep σ)) :
    run (forIn r s f) = Core.forLoop r.size s (fun i t =>
      finish id (run (f (r.start + i * r.step) t))) := rfl

-- The legacy elaborator accumulates the two mutable variables in reverse
-- order. Transport the entire loop, including its early exits and errors.
theorem legacy (r : Std.Legacy.Range) (s : MProd α β)
    (f : Nat → MProd α β → Action (ForInStep (MProd α β))) (k : MProd α β → View γ) :
    Core.seq (run (forIn r s f)) k =
    Core.seq (Core.forLoop r.size (s.snd, s.fst) (fun i t =>
      finish (fun v : MProd α β => (v.snd, v.fst)) (run (f (r.start + i * r.step) ⟨t.2, t.1⟩))))
      (fun t => k ⟨t.2, t.1⟩) := by
  funext cd
  rw [forRange, Ap.coreSeq, Ap.coreSeq, Ap.coreLoop, Ap.coreLoop]
  symm
  refine loopExc_link (fun v : MProd α β => (v.snd, v.fst)) _ _ ?_ _ _ (fun _ => rfl) _ s
  intro i t
  simp only [finish, Ap.coreSeq, Ap.coreRet]
  cases run (f (r.start + (r.size - min i r.size) * r.step) t) cd with
  | error => rfl
  | ok step => cases step <;> rfl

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

open Lean Meta Elab Command

/-- Zeta and beta reduce the elaborator's local join points. Rewrite a
    legacy loop before simplifying its children so that its continuation
    can be transported together with the accumulator. -/
def normalize (v : Expr) : MetaM Simp.Result := do
  let mut rules : SimpTheorems := {}
  for th in [``bind, ``bindView, ``legacy, ``forRange, ``pureView,
      ``lift, ``liftView, ``fail, ``branch] do
    rules ← rules.addConst th (post := false)
  for th in [``runView, ``guard, ``seqRet, ``seqFail, ``assoc, ``callBind,
      ``finishSeq, ``finishBranch, ``finishFail, ``finishDone, ``finishYield,
      ``id_eq, ``sizeRange, ``Nat.mul_one, ``Nat.zero_add,
      ``getFin, ``getUSize, ``getArray, ``setArray] do
    rules ← rules.addConst th
  let ctx ← Simp.mkContext (config := {zeta := false, implicitDefEqProofs := false}) (simpTheorems := #[rules])
  let methods := Simp.mkDefaultMethodsCore #[]
  let pre : Simp.Simproc := fun e => do
    -- Float shared computations out of the wrappers by conversion. Reduce
    -- aliases, tuple projections and join points without duplicating a call
    -- such as closeEnough in the condition and both loop exits.
    if (e.isAppOfArity ``run 2 || e.isAppOfArity ``finish 4) && e.appArg!.isLet then
      let .letE n ty val body nd := e.appArg! | unreachable!
      if val.isApp && ![``OfNat.ofNat, ``Prod.fst, ``Prod.snd, ``MProd.fst, ``MProd.snd].any val.isAppOf then
        return .visit {expr := .letE n ty val (mkApp e.appFn! body) nd}
      return .visit {expr := mkApp e.appFn! (body.instantiate1 val)}
    -- Expose the instance projection by conversion. Stop at May binds
    -- and scalar operations so callBind sequences failures left to right.
    if e.getAppNumArgs == 6 && (e.getArg! 2).isAppOf ``May &&
        [``HAdd.hAdd, ``HSub.hSub, ``HMul.hMul, ``HDiv.hDiv, ``HMod.hMod].any e.isAppOf then
      let b ← withCanUnfoldPred (fun _ c => pure (c.name != ``Bind.bind &&
        c.name.getPrefix != ``Checked.Arithmetic)) (limited .default (whnf e))
      if b != e then return .visit {expr := b}
    methods.pre e
  let (result, _) ← Simp.main v ctx {} {methods with pre}
  let used := result.expr.getUsedConstants
  if used.contains ``GetElem.getElem || used.contains ``GetElem?.getElem! then
    throwError "Tarn: expected a checked array read, use let x ← xs[i] with a Nat index"
  if used.contains ``run || used.contains ``finish then
    throwError "Tarn: could not normalize this do action to Core"
  return result

-- Each source equation is checked once and can also be used before vcgen.
def equation (n : Name) : CommandElabM Name := do
  let name := n ++ `stdCore
  if (← getEnv).contains name then return name
  let .defnInfo d ← getConstInfo n | throwError "expected a View definition"
  let (type, value) ← liftTermElabM do
    let result ← normalize d.value
    let type ← mkEq (mkConst n (d.levelParams.map mkLevelParam)) result.expr
    return (type, ← result.getProof)
  liftCoreM <| addDecl (.thmDecl {name, levelParams := d.levelParams, type, value})
  return name

end Tarn.Read.StdDo
