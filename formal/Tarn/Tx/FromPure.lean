/- The ordered interpretation of the surface do block. A successful turn
   threads the original account through, a failure discards the frame, and
   an early exit skips the remaining turns. -/
import Tarn.Tx.Turns
import Tarn.Surface.StdDo

namespace Tarn.Tx.FromPure
open Surface
variable {α β σ : Type}

def action (x : StdDo.Action α) : Tx α := View.toTx (liftM (StdDo.run x))

theorem start (x : StdDo.Action α) :
    View.toTx (liftM (StdDo.run x)) = action x := rfl

theorem seq (x : Surface.Pure α) (k : α → Surface.Pure β) :
    View.toTx (liftM (Core.seq x k)) =
    (View.toTx (liftM x) >>= fun a => View.toTx (liftM (k a))) := by
  unfold Core.seq
  rw [View.lift_bind, View.bind_eq]

theorem req (b : Bool) (e : List Nat) :
    View.toTx (liftM (Core.req (m := Surface.Pure) b e)) = Core.req b e := by
  unfold Core.req
  cases b <;> rfl

theorem bind (x : StdDo.Action α) (k : α → StdDo.Action β) :
    action (x >>= k) = (action x >>= fun a => action (k a)) :=
  seq (StdDo.run x) (fun a => StdDo.run (k a))

theorem ret (x : α) : action (pure x) = pure x := by
  change View.toTx (liftM (Core.ret (m := Surface.Pure) x)) = _
  unfold Core.ret
  rfl

theorem fail (d : List Nat) : action (throw d : StdDo.Action α) = throw d := by
  change View.toTx (liftM (Core.fail (m := Surface.Pure) d : Surface.Pure α)) = _
  unfold Core.fail
  rfl

theorem branch (p : Prop) [Decidable p] (a b : StdDo.Action α) :
    action (if p then a else b) = if p then action a else action b := by
  split <;> rfl

theorem read (x : Surface.Pure α) : action (liftM x) = View.toTx (liftM x) := rfl

theorem may (x : May α) : action (liftM x) = (liftM x : Tx α) := by
  change View.toTx (liftM (Core.call (m := Surface.Pure) x)) = _
  unfold Core.call
  cases x <;> rfl

theorem nested (x : StdDo.Action α) : action (StdDo.run x) = action x := rfl

theorem loadWord (off : Nat) :
    action (Surface.Pure.loadWord off) = Core.callWord off := by
  unfold Core.callWord
  rfl

theorem size :
    action Surface.Pure.calldataLength = Core.callSize := by
  unfold Core.callSize
  rfl

private theorem turns_eq (step : Nat → σ → Surface.Pure (ForInStep σ)) (n : Nat) (s : σ) :
    View.toTx (liftM (MonadTarn.turns step n s)) =
    turns (fun i a => View.toTx (liftM (step i a))) n s := by
  funext cd pre
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    change (match loopExc (fun r a => step r a cd.toCall) (n+1) s with
      | .ok a => RunWith.pure a pre
      | .error d => RunWith.reverts d) = _
    rw [loopExc, turns]
    change _ = Run.bind (View.toTx (liftM (step (n+1) s)) cd pre) _
    have e : (liftM (step (n+1) s) : View (ForInStep σ)) cd pre =
        step (n+1) s cd.toCall := rfl
    unfold View.toTx
    rw [e]
    cases step (n+1) s cd.toCall with
    | error => rfl
    | ok t => cases t with
      | done => rfl
      | yield a => exact ih a

theorem range (r : Std.Legacy.Range) (s : σ) (f : Nat → σ → StdDo.Action (ForInStep σ)) :
    action (forIn r s f) = forIn r s (fun i a => action (f i a)) := by
  change View.toTx (liftM (Core.forLoop (m := Surface.Pure) r.size s fun i a =>
    StdDo.finish id (StdDo.run (f (r.start + i * r.step) a)))) =
    Core.forLoop r.size s (fun i a => action (f (r.start + i * r.step) a) >>= fun
      | .done b => pure (.brk b)
      | .yield b => pure (.cont b))
  unfold Core.forLoop
  rw [turns_eq]
  congr 1
  funext i a
  unfold StdDo.finish Core.seq Core.ret
  rw [View.lift_bind, View.bind_eq]
  congr 1
  · rw [View.lift_bind, View.bind_eq]
    congr 1
    funext x
    cases x <;> rfl
  · funext x
    cases x <;> rfl

/-- Run the current call under the original lexical context. Moving it
    inside bind and range keeps reads in their proper loop iteration. -/
def contextual (body : CallCtx → StdDo.Action α) : StdDo.Action α :=
  fun cd => StdDo.run (body ⟨cd⟩) cd

theorem enterCall (body : CallCtx → StdDo.Action α) :
    Pure.withCall (fun [c : CallCtx] => StdDo.run (body c)) = StdDo.run (contextual body) := rfl

theorem noCall (x : StdDo.Action α) : contextual (fun _ => x) = x := rfl

theorem callBind (x : CallCtx → StdDo.Action α) (k : CallCtx → α → StdDo.Action β) :
    contextual (fun c => x c >>= k c) =
      (contextual x >>= fun a => contextual fun c => k c a) := by
  change (fun cd => Core.seq (m := Surface.Pure) (x ⟨cd⟩) (k ⟨cd⟩) cd) =
    Core.seq (m := Surface.Pure) (contextual x) _
  unfold Core.seq
  rfl

/-- A branch with a test independent of the call reads calldata only
    on the path it takes. Retain both continuations under the context. -/
theorem callBranch (p : Prop) [Decidable p] (yes no : CallCtx → StdDo.Action α) :
    contextual (fun c => if p then yes c else no c) =
      if p then contextual yes else contextual no := by
  by_cases h : p <;> simp [h]

theorem callRange (r : Std.Legacy.Range) (init : σ) (f : CallCtx → Nat → σ → StdDo.Action (ForInStep σ)) :
    contextual (fun c => forIn r init (f c)) =
      forIn r init (fun i a => contextual fun c => f c i a) := by
  change (fun cd => Core.forLoop (m := Surface.Pure) r.size init (fun i a =>
    StdDo.finish id (StdDo.run (f ⟨cd⟩ (r.start + i * r.step) a))) cd) =
    Core.forLoop (m := Surface.Pure) r.size init (fun i a =>
      StdDo.finish id (StdDo.run (contextual fun c => f c (r.start + i * r.step) a)))
  unfold Core.forLoop StdDo.finish Core.seq
  rfl

theorem callRead (i : Nat) (k : CallCtx → Nat → StdDo.Action α) :
    contextual (fun c => k c (@Surface.loadWord c i)) =
      (liftM (Pure.loadWord i) >>= fun a => contextual fun c => k c a) := by
  change _ = Core.seq (m := Surface.Pure) (Pure.loadWord i) _
  unfold Core.seq
  rfl

theorem callWords (ws : List Nat) (k : CallCtx → Nat → StdDo.Action α) :
    contextual (fun c => k c (letI : CallCtx := c; Surface.keccakNat ws)) =
      (liftM (Pure.keccakNat ws) >>= fun a => contextual fun c => k c a) := by
  change _ = Core.seq (m := Surface.Pure) (Pure.keccakNat ws) _
  unfold Core.seq
  rfl

theorem callPacked (ps : List (Nat × Nat × Nat)) (k : CallCtx → Nat → StdDo.Action α) :
    contextual (fun c => k c (letI : CallCtx := c; Surface.keccakPacked ps)) =
      (liftM (Pure.keccakPacked ps) >>= fun a => contextual fun c => k c a) := by
  change _ = Core.seq (m := Surface.Pure) (Pure.keccakPacked ps) _
  unfold Core.seq
  rfl

theorem readWord (i : Nat) : View.toTx (liftM (Pure.loadWord i)) = Core.callWord i := by
  unfold Core.callWord
  rfl

/-- Preserve the bound of a digest when a loop carries it as a word. -/
def digestWord (ps : List (Nat × Nat × Nat)) : Tx U256 := fun cd s =>
  .pure ⟨keccakOf cd.toCall ps, Nat.mod_lt _ (by decide)⟩ s

theorem digest_eq (ps : List (Nat × Nat × Nat)) (k : Nat → Tx α) :
    (Core.hashPacked ps >>= k) = (digestWord ps >>= fun w => k w.val) := by
  unfold Core.hashPacked
  rfl

theorem packedNat (ps : List (Nat × Nat × Nat)) :
    View.toTx (liftM (Pure.keccakPacked ps)) = Core.hashPacked ps := by
  unfold Core.hashPacked
  rfl

theorem wordsNat (ws : List Nat) :
    View.toTx (liftM (Pure.keccakNat ws)) = Core.hashPacked (ws.map fun w => (w,0,32)) := by
  have eq : ws.flatMap wordBytes = cutBytes ((ws.map fun w => (w,0,32)).map Prod.fst)
      ((ws.map fun w => (w,0,32)).map Prod.snd) := by
    induction ws with
    | nil => rfl
    | cons x xs ih =>
      rw [List.flatMap_cons,ih,List.map_cons,List.map_cons,List.map_cons,cutBytes]
      have len : (wordBytes x).length = 32 := by simp [wordBytes]
      simp only [List.drop_zero,List.take_of_length_le (Nat.le_of_eq len)]
  funext cd s
  unfold Core.hashPacked
  change RunWith.pure (cd.chain.hash (ws.flatMap wordBytes) % W) s = _
  rw [eq]
  rfl

theorem hashes (ws : List Nat) :
    action (Pure.keccakNat ws) = Core.hashPacked (ws.map fun w => (w,0,32)) := wordsNat ws

theorem slices (ps : List (Nat × Nat × Nat)) :
    action (Pure.keccakPacked ps) = Core.hashPacked ps := packedNat ps

end Tarn.Tx.FromPure
