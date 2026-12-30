/- Equations for reading Pure helpers in an ordered entry. The execution
   model of a lifted action is unchanged. -/
import Tarn.Surface.StdDo
import Tarn.Surface.PreludeSpec
import Tarn.Tx.Written

namespace Tarn.Tx.View
open Tarn.Surface
section
open StdDo

variable {α β : Type}

theorem run_bind (x : Action α) (k : α → Action β) :
    run (x >>= k) = (run x >>= fun a => run (k a)) := by
  change Core.seq (m := Surface.Pure) (run x) (fun a => run (k a)) = _
  unfold Core.seq
  rfl

theorem run_bind_pure (x : Surface.Pure α) (k : α → Action β) :
    run (Bind.bind (m := Action) x k) = (x >>= fun a => run (k a)) := by
  change Core.seq (m := Surface.Pure) x (fun a => run (k a)) = _
  unfold Core.seq
  rfl

theorem run_action (x : Surface.Pure α) : run x = x := rfl

theorem run_pure (x : α) : run (pure x) = pure x := by
  change Core.ret (m := Surface.Pure) x = _
  unfold Core.ret
  rfl

theorem run_throw (e : List Nat) : run (throw e : Action α) = throw e := by
  change Core.fail (m := Surface.Pure) e = _
  unfold Core.fail
  rfl

theorem run_lift (x : Surface.Pure α) : run (liftM x) = x := rfl

theorem run_if (p : Prop) [Decidable p] (x y : Action α) :
    run (if p then x else y) = if p then run x else run y := by split <;> rfl

theorem run_else (p : Prop) [Decidable p] (x : Action α) (y : Surface.Pure α) :
    run (if p then x else y) = if p then run x else y := by by_cases h : p <;> simp only [h,ite_true,ite_false] <;> rfl

theorem run_then (p : Prop) [Decidable p] (x : Surface.Pure α) (y : Action α) :
    run (if p then x else y) = if p then x else run y := by by_cases h : p <;> simp only [h,ite_true,ite_false] <;> rfl

theorem load_u256 (off : Nat) : (liftM (Pure.wordAt off) : View U256).toTx =
    Tx.argument off := rfl

theorem lift_if (p : Prop) [Decidable p] (x y : Surface.Pure α) :
    (liftM (if p then x else y) : View α) = if p then liftM x else liftM y := by split <;> rfl

theorem lift_throw (e : List Nat) :
    (liftM (throw e : Surface.Pure α) : View α) = throw e := rfl

theorem call_size : (liftM Pure.calldataLength : View Nat).toTx = Core.callSize := by
  unfold Core.callSize
  rfl

theorem call_value : (liftM Pure.callValue : View U256).toTx = Tx.received := rfl

theorem load_word (off : Nat) : (liftM (Pure.loadWord off) : View Nat).toTx =
    (Tx.argument off >>= fun w => pure w.val) := rfl

theorem load_byte (off : Nat) : (liftM (Pure.byteAt off) : View Nat).toTx =
    (Core.callWord off >>= fun w => pure (wbyte 0 w)) := by
  unfold Core.callWord
  rfl

theorem load_bytes32 (off : Nat) : (liftM (bytes32At off) : View Bytes32).toTx =
    (Tx.argument off >>= fun w => pure ⟨w.val, w.bound⟩) := rfl

theorem load_scalar (off len : Nat) : (liftM (Pure.readScalar off len) : View Bytes32).toTx =
    (Tx.argument off >>= fun w => pure ((⟨w.val, w.bound⟩ : Bytes32) >>>
      (⟨wsub 256 (wmul 8 len), Nat.mod_lt _ (by decide)⟩ : Bytes32))) := rfl

theorem slice_hash (off len : Nat) : (liftM (Pure.keccakBytes off len) : View Bytes32).toTx =
    (Core.hashData off len >>= fun h => pure (Word256.ofNat h)) := by
  unfold Core.hashData
  funext cd s
  change RunWith.pure (α := Bytes32) ⟨_,_⟩ s =
    .pure (Word256.ofNat (Tarn.keccakBytes cd.toCall (dataBytes cd.toCall off len))) s
  simp [Word256.ofNat,Tarn.keccakBytes]
  rfl

theorem packed [KeccakPart α] (x : α) :
    (liftM (Surface.keccak x) : View Bytes32).toTx =
      (Core.hashPacked (KeccakPart.parts x) >>= fun n => pure (Word256.ofNat n)) := by
  unfold Core.hashPacked
  funext cd s
  change RunWith.pure (α := Bytes32) ⟨_,_⟩ s = .pure (Word256.ofNat (digest cd.toCall x)) s
  simp [Word256.ofNat,digest,keccakOf,Call.hashParts,W]

private theorem applied (x : Surface.Pure α) (cd : TxCall) (s : Own) :
    (liftM x : View α).toTx cd s = match x cd.toCall with
    | .ok a => .pure a s
    | .error e => .reverts e := rfl

private theorem bind_applied (x : Tx α) (k : α → Tx β) (cd : TxCall) (s : Own) :
    (x >>= k) cd s = Run.bind (x cd s) (fun a => k a cd) := rfl

theorem lift_turns (f : Nat → α → Surface.Pure (ForInStep α)) (n : Nat) (a : α) :
    (liftM (MonadTarn.turns f n a) : View α).toTx =
      turns (fun i x => (liftM (f i x) : View (ForInStep α)).toTx) n a := by
  funext cd s
  induction n generalizing a with
  | zero => rw [turns]; rfl
  | succ n ih =>
    rw [turns,bind_applied,applied,applied]
    have run : MonadTarn.turns f (n+1) a cd.toCall =
        loopExc (fun i x => f i x cd.toCall) (n+1) a := rfl
    rw [run,loopExc]
    cases f (n+1) a cd.toCall with
    | error => rfl
    | ok step => cases step with
      | done => rfl
      | yield b => exact ih b

theorem lift_range (r : Std.Legacy.Range) (a : α) (f : Nat → α → Action (ForInStep α)) :
    (liftM (run (forIn r a f)) : View α).toTx =
      forIn r a (fun i x => (liftM (run (f i x)) : View (ForInStep α)).toTx) := by
  change (liftM (Core.forLoop (m := Surface.Pure) r.size a (fun i x =>
    finish id (run (f (r.start + i * r.step) x)))) : View α).toTx =
    Core.forLoop r.size a (fun i x => (liftM (run (f (r.start + i * r.step) x)) :
      View (ForInStep α)).toTx >>= fun
        | .done b => pure (.brk b)
        | .yield b => pure (.cont b))
  unfold Core.forLoop
  rw [lift_turns]
  congr 1
  funext i x cd s
  simp only [finish,Core.seq,Core.ret,lift_bind,bind_eq,lift_pure,pure_eq]
  simp only [bind_applied,applied]
  cases run (f (r.start + (r.size - min i r.size) * r.step) x) cd.toCall with
  | error => rfl
  | ok t => cases t <;> rfl

end
open StdDo (Action run)

theorem wordParts (x : Word256 d) : KeccakPart.parts x = [(x.val,0,32)] := rfl
theorem addressParts (x : Address) : KeccakPart.parts x = [(x.val,12,20)] := rfl
theorem power (a b : U256) : a.wexp b = ⟨wexp a.val b.val,Nat.mod_lt _ (by decide)⟩ := rfl

theorem run_may {α : Type} (x : May α) : run (liftM x) = (liftM x : Surface.Pure α) := by
  change Core.call (m := Surface.Pure) x = _
  unfold Core.call
  cases x <;> rfl

theorem lift_may {α : Type} (x : May α) :
    (liftM (liftM x : Surface.Pure α) : View α).toTx = (liftM x : Tx α) := by
  cases x <;> rfl

theorem run_add (a b : U256) :
    run (@HAdd.hAdd U256 U256 (Action U256) (@StdDo.instHAddActionOfEnabled U256 inferInstance ⟨trivial⟩) a b) =
      (liftM (a + b : May U256) : Surface.Pure U256) :=
  run_may (a + b : May U256)

theorem run_sub (a b : U256) :
    run (@HSub.hSub U256 U256 (Action U256) (@StdDo.instHSubActionOfEnabled U256 inferInstance ⟨trivial⟩) a b) =
      (liftM (a - b : May U256) : Surface.Pure U256) :=
  run_may (a - b : May U256)

theorem run_mul (a b : U256) :
    run (@HMul.hMul U256 U256 (Action U256) (@StdDo.instHMulActionOfEnabled U256 inferInstance ⟨trivial⟩) a b) =
      (liftM (a * b : May U256) : Surface.Pure U256) :=
  run_may (a * b : May U256)

theorem run_div (a b : U256) :
    run (@HDiv.hDiv U256 U256 (Action U256) (@StdDo.instHDivActionOfEnabled U256 inferInstance ⟨trivial⟩) a b) =
      (liftM (a / b : May U256) : Surface.Pure U256) :=
  run_may (a / b : May U256)

theorem run_mod (a b : U256) :
    run (@HMod.hMod U256 U256 (Action U256) (@StdDo.instHModActionOfEnabled U256 inferInstance ⟨trivial⟩) a b) =
      (liftM (a % b : May U256) : Surface.Pure U256) :=
  run_may (a % b : May U256)

theorem flag_decide (b : Bool) {_ : Decidable (b = true)} :
    boolWord (decide (b = true)) = boolWord b := by simp

end Tarn.Tx.View

namespace Tarn.Tx.Link

theorem hashedData (cd : TxCall) (s : Own) (off len : Nat) (k : Nat → Entry) {r : Run}
    (h : k (cd.chain.hash (bytesAt cd.data off len) % W) cd s = r) :
    (Core.hashData off len >>= k) cd s = r := by
  have bytes : (bytesAt cd.data off len).map (· % 256) = bytesAt cd.data off len := by
    clear h
    induction len generalizing off with
    | zero => rfl
    | succ n ih => simp [bytesAt,ih]
  unfold Core.hashData
  change k (Tarn.keccakBytes cd.toCall (dataBytes cd.toCall off len)) cd s = r
  unfold Tarn.keccakBytes dataBytes
  change k (cd.chain.hash ((bytesAt cd.data off len).map (· % 256)) % W) cd s = r
  rw [bytes]
  exact h

/-- Project a loop onto a state of words. Every initial state and back edge
    has to decode to precisely the original value. -/
theorem asWords {σ τ : Type} (unpack : τ → σ) (n : Nat) (init : τ)
    (turn : Nat → σ → (σ → Own → Run) → Entry) (rest : σ → Entry)
    (packed : Nat → τ → (τ → Own → Run) → Entry)
    (same : ∀ i a next, turn i (unpack a) next = packed i a (fun b => next (unpack b))) :
    loop n (unpack init) turn rest = loop n init packed (fun a => rest (unpack a)) := by
  funext cd
  unfold loop
  suffices ∀ r a, loopFrom n turn rest cd r (unpack a) =
      loopFrom n packed (fun a => rest (unpack a)) cd r a from this n init
  intro r
  induction r with
  | zero => intro a; rfl
  | succ r ih =>
    intro a
    rw [loopFrom,loopFrom,same]
    exact congrArg (fun k => packed _ a k cd) (funext ih)

theorem filledWords {σ τ : Type} (unpack : τ → σ) (n : Nat) (init : τ)
    (turn : Nat → σ → (σ → Own → Run) → (σ → Own → Run) → Entry) (rest : σ → Entry)
    (packed : Nat → τ → (τ → Own → Run) → (τ → Own → Run) → Entry)
    (same : ∀ i a next out, turn i (unpack a) next out =
      packed i a (fun b => next (unpack b)) (fun b => out (unpack b))) :
    filled n (unpack init) turn rest = filled n init packed (fun a => rest (unpack a)) := by
  funext cd
  unfold filled
  exact congrFun (asWords unpack n init (fun i a k => turn i a k (fun b => rest b cd)) rest
    (fun i a k => packed i a k (fun b => rest (unpack b) cd))
    (fun i a k => same i a k (fun b => rest b cd))) cd

/-- A table of words viewed as natural numbers in a Pure helper. -/
def asNats (xs : Array U256) := xs.map Word256.val

def cell (xs : Array U256) (i : Nat) := xs[i]!

theorem asNats_get (xs : Array U256) (i : Nat) :
    Surface.StdDo.uncheckedRead (asNats xs) i = (cell xs i).val := by
  rw [Surface.StdDo.uncheckedRead,cell,asNats,getElem!_def,Array.getElem?_map,getElem!_def]
  cases xs[i]? <;> rfl

theorem asNats_set (xs : Array U256) (i : Nat) (x : U256) :
    (asNats xs).set! i x.val = asNats (xs.set! i x) := by
  simp only [asNats,Array.set!_eq_setIfInBounds,Array.map_setIfInBounds]

theorem asNats_replicate (n : Nat) (x : U256) :
    Array.replicate n x.val = asNats (Array.replicate n x) := by
  rw [asNats,Array.map_replicate]

theorem takeCell (xs : Array U256) (i : Nat) (k : U256 → Entry) :
    k (cell xs i) = (peek xs i >>= k) := rfl

theorem writeCell (xs : Array U256) (i : Nat) (x : U256) (k : Array U256 → Entry) :
    k (xs.set! i x) = (poke xs i x >>= k) := rfl

end Tarn.Tx.Link
