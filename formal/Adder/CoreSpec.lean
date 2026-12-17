import Adder.Core
import Std.Tactic.Do

namespace Adder.Core
open Surface Std.Do

abbrev Shape : PostShape := .arg Call (.except (List Nat) .pure)
instance : WP View Shape := inferInstanceAs (WP (ReaderT Call May) _)

variable {α β σ : Type}

private def post (Q : PostCond α Shape) (cd : Call) : May α → SPred []
  | .ok x => Q.1 x cd
  | .error e => Q.2.1 e

private theorem pointwise (x : View α) (P : Assertion Shape) (Q : PostCond α Shape) :
    Triple x P Q ↔ ∀ cd, (P cd).down → (post Q cd (x cd)).down := by
  change (∀ cd, (P cd).down → _) ↔ _
  apply forall_congr'
  intro cd
  change (_ → (wp⟦x cd⟧ (fun a => Q.1 a cd, Q.2)).down) ↔ _
  cases x cd <;> rfl

@[spec] theorem ret_spec (a : α) (Q : PostCond α Shape) :
    Triple (ret a : View α) (Q.1 a) Q := by unfold ret; exact SPred.entails.refl _

@[spec] theorem fail_spec (e : List Nat) (Q : PostCond α Shape) :
    Triple (fail e : View α) (fun _ => Q.2.1 e) Q := by unfold fail; exact SPred.entails.refl _

@[spec] theorem seq_spec (x : View α) (k : α → View β) (Q : PostCond β Shape) :
    Triple (seq x k) (wp⟦x⟧ (fun a => wp⟦k a⟧ Q, Q.2)) Q := by
  rw [pointwise, seq]
  intro cd
  rw [View.runBind]
  change (wp⟦x cd⟧ (fun a => (wp⟦k a⟧ Q) cd, Q.2)).down → _
  cases x cd with
  | error => exact id
  | ok a =>
    change _ → (post Q cd (k a cd)).down
    change (wp⟦k a cd⟧ (fun b => Q.1 b cd, Q.2)).down → _
    cases k a cd <;> exact id

@[spec] theorem req_spec (ok : Bool) (e : List Nat) (Q : PostCond Unit Shape) :
    Triple (req ok e : View Unit) (if !ok then fun _ => Q.2.1 e else Q.1 ()) Q := by
  unfold req
  split <;> exact SPred.entails.refl _

@[spec] theorem branch_spec (p : Prop) [Decidable p] (x y : View α) (Q : PostCond α Shape) :
    ∀ P, (p → Triple x P Q) → (¬p → Triple y P Q) → Triple (branch p x y) P Q := by
  intro P yes no
  unfold branch
  split
  · exact yes ‹_›
  · exact no ‹_›

@[spec] theorem seqStep_spec (x : View (LoopStep σ)) (k : σ → View (LoopStep σ))
    (Q : PostCond (LoopStep σ) Shape) :
    Triple (seqStep x k) (wp⟦x⟧ (fun
      | .cont s => wp⟦k s⟧ Q
      | .brk s => Q.1 (.brk s), Q.2)) Q := by
  unfold seqStep
  apply (pointwise ..).mpr
  intro cd
  rw [View.runBind]
  change (wp⟦x cd⟧ (_, Q.2)).down → _
  cases x cd with
  | error => exact id
  | ok a =>
    cases a with
    | brk => exact id
    | cont s =>
      change (wp⟦k s cd⟧ (fun b => Q.1 b cd, Q.2)).down → (post Q cd (k s cd)).down
      cases k s cd <;> exact id

@[spec_invariant_type] abbrev LoopInv (σ : Type) := Nat → σ → Assertion Shape

/-- Continue re-establishes the invariant at the next index. A break must
    establish the postcondition immediately. Both paths preserve reverts. -/
@[spec] theorem forLoop_spec (n : Nat) (init : σ) (step : Nat → σ → View (LoopStep σ))
    (inv : LoopInv σ) (Q : PostCond σ Shape)
    (turn : ∀ i s, i < n → Triple (step i s) (inv i s) ((fun
      | .cont t => inv (i+1) t
      | .brk t => Q.1 t), Q.2))
    (finish : ∀ s, inv n s ⊢ₛ Q.1 s) :
    Triple (forLoop n init step) (inv 0 init) Q := by
  rw [pointwise, forLoop]
  intro cd
  simp only [MonadAdder.turns]
  suffices ∀ k s, k ≤ n → (inv (n-k) s cd).down →
      (post Q cd (loopExc (fun r t => (step (n-min r n) t >>= fun
        | .cont v => pure (.yield v)
        | .brk v => pure (.done v)) cd) k s)).down from
    by have h := this n init (Nat.le_refl n); rw [Nat.sub_self] at h; exact h
  intro k
  induction k with
  | zero => exact fun s _ => finish s cd
  | succ k ih =>
    intro s hk hs
    have h := (pointwise ..).mp (turn (n-(k+1)) s (by omega)) cd hs
    rw [loopExc, Nat.min_eq_left hk, View.runBind]
    cases he : step (n-(k+1)) s cd with
    | error => rw [he] at h; exact h
    | ok a =>
      rw [he] at h
      cases a with
      | brk => exact h
      | cont v =>
        apply ih v (by omega)
        rw [show n-k = n-(k+1)+1 by omega]
        exact h

@[spec] theorem call_spec (x : May α) (Q : PostCond α Shape) :
    Triple (call x : View α) (fun cd => post Q cd x) Q := by
  rw [pointwise, call.eq_def]
  cases x <;> exact fun _ => id

@[spec] theorem arrNew_spec (n : Nat) (v : α) (Q : PostCond (Array α) Shape) :
    Triple (arrNew n v : View _) (Q.1 (Array.replicate n v)) Q := by
  unfold arrNew
  exact SPred.entails.refl _

@[spec] theorem arrGet_spec [Inhabited α] (a : Array α) (i : Nat) (Q : PostCond α Shape) :
    Triple (arrGet a i : View _) (if i < a.size then Q.1 a[i]! else
      fun _ => Q.2.1 (panicPayload 0x32)) Q := by
  unfold arrGet Checked.get
  split <;> exact SPred.entails.refl _

@[spec] theorem arrSet_spec (a : Array α) (i : Nat) (v : α) (Q : PostCond (Array α) Shape) :
    Triple (arrSet a i v : View _) (if i < a.size then Q.1 (a.set! i v) else
      fun _ => Q.2.1 (panicPayload 0x32)) Q := by
  unfold arrSet Checked.set
  split <;> exact SPred.entails.refl _

@[spec] theorem tableGet_spec (a : Array Nat) (i : Nat) (Q : PostCond Nat Shape) :
    Triple (tableGet a i : View _) (if i < a.size then Q.1 a[i]! else
      fun _ => Q.2.1 (panicPayload 0x32)) Q := by
  unfold tableGet Checked.get
  split <;> exact SPred.entails.refl _

@[spec] theorem callWord_spec (off : Nat) (Q : PostCond Nat Shape) :
    Triple (callWord off : View Nat) (fun cd => Q.1 (cd.word off) cd) Q := by
  unfold callWord
  exact SPred.entails.refl _

@[spec] theorem callSize_spec (Q : PostCond Nat Shape) :
    Triple (callSize : View Nat) (fun cd => Q.1 (dataSize cd) cd) Q := by
  unfold callSize
  exact SPred.entails.refl _

@[spec] theorem callValue_spec (Q : PostCond Nat Shape) :
    Triple (callValue : View Nat) (fun cd => Q.1 (Adder.callValue cd) cd) Q := by
  unfold callValue
  exact SPred.entails.refl _

@[spec] theorem hash_spec (xs : List Nat) (Q : PostCond Nat Shape) :
    Triple (hash xs : View Nat) (fun cd => Q.1 (keccak cd xs) cd) Q := by
  unfold hash
  exact SPred.entails.refl _

@[spec] theorem precompile_spec (p : Precompile) (xs : List Nat) (Q : PostCond (Option Nat) Shape) :
    Triple (precompile p xs : View _) (fun cd => Q.1 (precompileWord cd p xs) cd) Q := by
  unfold precompile
  exact SPred.entails.refl _

@[spec] theorem hashData_spec (off len : Nat) (Q : PostCond Nat Shape) :
    Triple (hashData off len : View Nat) (fun cd => Q.1 (keccakBytes cd (dataBytes cd off len)) cd) Q := by
  unfold hashData
  exact SPred.entails.refl _

@[spec] theorem hashArray_spec (a : Array Nat) (s n w : Nat) (Q : PostCond Nat Shape) :
    Triple (hashArray a s n w : View Nat) (fun cd => Q.1 (keccakBytes cd (arrBytes a s n w)) cd) Q := by
  unfold hashArray
  exact SPred.entails.refl _

@[spec] theorem hashPacked_spec (xs : List (Nat × Nat × Nat)) (Q : PostCond Nat Shape) :
    Triple (hashPacked xs : View Nat) (fun cd => Q.1 (keccakOf cd xs) cd) Q := by
  unfold hashPacked
  exact SPred.entails.refl _

@[spec] theorem preData_spec (p : Precompile) (o n l : Nat) (Q : PostCond (Option Nat) Shape) :
    Triple (preData p o n l : View _) (fun cd => Q.1 (Kernel.preAt cd p (dataBytes cd o n) l) cd) Q := by
  unfold preData
  exact SPred.entails.refl _

@[spec] theorem preArray_spec (p : Precompile) (a : Array Nat) (s n l : Nat) (Q : PostCond (Option Nat) Shape) :
    Triple (preArray p a s n l : View _) (fun cd => Q.1 (Kernel.preAt cd p (arrBytes a s n 32) l) cd) Q := by
  unfold preArray
  exact SPred.entails.refl _

@[spec] theorem expect_spec (x : Option α) (e : List Nat) (Q : PostCond α Shape) :
    Triple (expect x e : View α) (match x with
      | some a => Q.1 a
      | none => fun _ => Q.2.1 e) Q := by
  cases x <;> rw [expect.eq_def] <;> exact SPred.entails.refl _

@[spec] theorem caseOption_spec (x : Option α) (no : View β) (yes : α → View β)
    (Q : PostCond β Shape) :
    Triple (caseOption x no yes) (match x with
      | some a => wp⟦yes a⟧ Q
      | none => wp⟦no⟧ Q) Q := by
  cases x <;> rw [caseOption.eq_def] <;> exact SPred.entails.refl _

@[spec] theorem hashPrefix_spec (x o n : Nat) (Q : PostCond Nat Shape) :
    Triple (hashPrefix x o n : View Nat)
      (fun cd => Q.1 (keccakBytes cd (wordBytes x ++ dataBytes cd o n)) cd) Q := by
  unfold hashPrefix
  exact SPred.entails.refl _

@[spec] theorem prePrefix_spec (p : Precompile) (a : Array Nat) (n l : Nat) (Q : PostCond (Option Nat) Shape) :
    Triple (prePrefix p a n l : View _) (fun cd => Q.1 (Kernel.preAt cd p (prefixBytes a n) l) cd) Q := by
  unfold prePrefix
  exact SPred.entails.refl _

end Adder.Core
