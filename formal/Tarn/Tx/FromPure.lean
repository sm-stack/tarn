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

end Tarn.Tx.FromPure
