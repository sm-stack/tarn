import Tarn.Core
import Std.WP

namespace Tarn.Core
open Surface Std.WP Lean.Order

variable {α β σ : Type} {E : List Nat → Prop}

/-- A view reads one immutable call. A revert carries its original payload. -/
instance : WP (Pure α) α (Call → Prop) (List Nat → Prop) :=
  inferInstanceAs (WP (ReaderT Call May α) _ _ _)

private theorem pointwise (x : Pure α) (P : Call → Prop) (Q : α → Call → Prop) :
    Triple x P Q E ↔ ∀ cd, P cd → wp (x cd) (fun a => Q a cd) E :=
  Triple.iff

@[spec] theorem ret_spec (a : α) (Q : α → Call → Prop) :
    Triple (ret a : Pure α) (Q a) Q E := by
  unfold ret
  exact ⟨PartialOrder.rel_refl⟩

@[spec] theorem fail_spec (e : List Nat) (Q : α → Call → Prop) :
    Triple (fail e : Pure α) (fun _ => E e) Q E := by
  unfold fail
  exact ⟨PartialOrder.rel_refl⟩

@[spec] theorem seq_spec (x : Pure α) (k : α → Pure β) (Q : β → Call → Prop) :
    Triple (seq x k) (wp x (fun a => wp (k a) Q E) E) Q E := by
  rw [pointwise, seq]
  intro cd
  rw [Pure.runBind]
  change wp (x cd) _ E → _
  cases x cd <;> exact id

@[spec] theorem req_spec (ok : Bool) (e : List Nat) (Q : Unit → Call → Prop) :
    Triple (req ok e : Pure Unit) (wp (if !ok then fail e else ret () : Pure Unit) Q E) Q E := by
  unfold req fail ret
  exact ⟨PartialOrder.rel_refl⟩

@[spec] theorem branch_spec (p : Prop) [Decidable p] (x y : Pure α) (Q : α → Call → Prop) :
    Triple (branch p x y) (wp (if p then x else y) Q E) Q E := by
  unfold branch
  exact ⟨PartialOrder.rel_refl⟩

/-- A step has two exits. Giving each constructor its own rule lets vcgen
    continue into the code after a break without stopping at a match. -/
instance : WP (LoopStep σ) σ (Call → Prop) (σ → Call → Prop) where
  trans step := ⟨fun next exit => match step with
    | .cont s => next s
    | .brk s => exit s⟩
  trans_monotone step := fun _ _ _ _ hexit hnext => by
    cases step with
    | cont s => exact hnext s
    | brk s => exact hexit s

@[spec] theorem cont_spec (s : σ) (next exit : σ → Call → Prop) :
    Triple (.cont s : LoopStep σ) (next s) next exit :=
  ⟨PartialOrder.rel_refl⟩

@[spec] theorem brk_spec (s : σ) (next exit : σ → Call → Prop) :
    Triple (.brk s : LoopStep σ) (exit s) next exit :=
  ⟨PartialOrder.rel_refl⟩

@[spec] theorem seqStep_spec (x : Pure (LoopStep σ)) (k : σ → Pure (LoopStep σ))
    (Q : LoopStep σ → Call → Prop) :
    Triple (seqStep x k) (wp x (fun a =>
      wp a (fun s => wp (k s) Q E) (fun s => Q (.brk s))) E) Q E := by
  rw [pointwise, seqStep]
  intro cd
  rw [Pure.runBind]
  change wp (x cd) _ E → _
  cases x cd with
  | error => exact id
  | ok a => cases a <;> exact id

@[spec_invariant_type] def LoopInv (σ : Type) := Nat → σ → Call → Prop

/-- Continue re-establishes the invariant at the next index. A break must
    establish the postcondition immediately. Both paths preserve reverts. -/
@[spec] theorem forLoop_spec (n : Nat) (init : σ) (step : Nat → σ → Pure (LoopStep σ))
    (inv : LoopInv σ) (Q : σ → Call → Prop)
    (turn : ∀ i s, i < n → Triple (step i s) (inv i s) (fun a => wp a (inv (i+1)) Q) E)
    (finish : ∀ s, inv n s ⊑ Q s) :
    Triple (forLoop n init step) (inv 0 init) Q E := by
  rw [pointwise, forLoop]
  intro cd
  simp only [MonadTarn.turns]
  suffices ∀ k s, k ≤ n → inv (n-k) s cd →
      wp (loopExc (fun r t => (step (n-min r n) t >>= fun
        | .cont v => pure (.yield v)
        | .brk v => pure (.done v)) cd) k s) (fun a => Q a cd) E from
    by have h := this n init (Nat.le_refl n); rw [Nat.sub_self] at h; exact h
  intro k
  induction k with
  | zero => exact fun s _ => finish s cd
  | succ k ih =>
    intro s hk hs
    have h := (pointwise ..).mp (turn (n-(k+1)) s (by omega)) cd hs
    rw [loopExc, Nat.min_eq_left hk, Pure.runBind]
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

@[spec] theorem call_spec (x : May α) (Q : α → Call → Prop) :
    Triple (call x : Pure α) (fun cd => wp x (fun a => Q a cd) E) Q E := by
  rw [pointwise, call.eq_def]
  cases x <;> exact fun _ => id

@[spec] theorem ok_spec (a : α) (Q : α → Prop) :
    Triple (Except.ok a : May α) (Q a) Q E :=
  ⟨PartialOrder.rel_refl⟩

@[spec] theorem error_spec (e : List Nat) (Q : α → Prop) :
    Triple (Except.error e : May α) (E e) Q E :=
  ⟨PartialOrder.rel_refl⟩

@[spec] theorem arrNew_spec (n : Nat) (v : α) (Q : Array α → Call → Prop) :
    Triple (arrNew n v : Surface.Pure _) (Q (Array.replicate n v)) Q E := by
  unfold arrNew
  exact ⟨PartialOrder.rel_refl⟩

@[spec] theorem arrGet_spec [Inhabited α] (a : Array α) (i : Nat) (Q : α → Call → Prop) :
    Triple (arrGet a i : Surface.Pure _)
      (wp (if i < a.size then ret a[i]! else fail (panicPayload 0x32) : Pure α) Q E) Q E := by
  unfold arrGet Checked.get ret fail
  exact ⟨PartialOrder.rel_refl⟩

@[spec] theorem arrSet_spec (a : Array α) (i : Nat) (v : α) (Q : Array α → Call → Prop) :
    Triple (arrSet a i v : Surface.Pure _)
      (wp (if i < a.size then ret (a.set! i v) else fail (panicPayload 0x32) : Pure (Array α)) Q E) Q E := by
  unfold arrSet Checked.set ret fail
  exact ⟨PartialOrder.rel_refl⟩

@[spec] theorem tableGet_spec (a : Array Nat) (i : Nat) (Q : Nat → Call → Prop) :
    Triple (tableGet a i : Surface.Pure _)
      (wp (if i < a.size then ret a[i]! else fail (panicPayload 0x32) : Pure Nat) Q E) Q E := by
  unfold tableGet Checked.get ret fail
  exact ⟨PartialOrder.rel_refl⟩

@[spec] theorem callWord_spec (off : Nat) (Q : Nat → Call → Prop) :
    Triple (callWord off : Pure Nat) (fun cd => Q (cd.word off) cd) Q E := by
  unfold callWord
  exact ⟨PartialOrder.rel_refl⟩

@[spec] theorem callSize_spec (Q : Nat → Call → Prop) :
    Triple (callSize : Pure Nat) (fun cd => Q (dataSize cd) cd) Q E := by
  unfold callSize
  exact ⟨PartialOrder.rel_refl⟩

@[spec] theorem callValue_spec (Q : Nat → Call → Prop) :
    Triple (callValue : Pure Nat) (fun cd => Q (Tarn.callValue cd) cd) Q E := by
  unfold callValue
  exact ⟨PartialOrder.rel_refl⟩

@[spec] theorem hash_spec (xs : List Nat) (Q : Nat → Call → Prop) :
    Triple (hash xs : Pure Nat) (fun cd => Q (keccak cd xs) cd) Q E := by
  unfold hash
  exact ⟨PartialOrder.rel_refl⟩

@[spec] theorem precompile_spec (p : Precompile) (xs : List Nat) (Q : Option Nat → Call → Prop) :
    Triple (precompile p xs : Surface.Pure _) (fun cd => Q (precompileWord cd p xs) cd) Q E := by
  unfold precompile
  exact ⟨PartialOrder.rel_refl⟩

@[spec] theorem hashData_spec (off len : Nat) (Q : Nat → Call → Prop) :
    Triple (hashData off len : Pure Nat) (fun cd => Q (keccakBytes cd (dataBytes cd off len)) cd) Q E := by
  unfold hashData
  exact ⟨PartialOrder.rel_refl⟩

@[spec] theorem hashArray_spec (a : Array Nat) (s n w : Nat) (Q : Nat → Call → Prop) :
    Triple (hashArray a s n w : Pure Nat) (fun cd => Q (keccakBytes cd (arrBytes a s n w)) cd) Q E := by
  unfold hashArray
  exact ⟨PartialOrder.rel_refl⟩

@[spec] theorem hashPacked_spec (xs : List (Nat × Nat × Nat)) (Q : Nat → Call → Prop) :
    Triple (hashPacked xs : Pure Nat) (fun cd => Q (keccakOf cd xs) cd) Q E := by
  unfold hashPacked
  exact ⟨PartialOrder.rel_refl⟩

@[spec] theorem preData_spec (p : Precompile) (o n l : Nat) (Q : Option Nat → Call → Prop) :
    Triple (preData p o n l : Surface.Pure _) (fun cd => Q (Kernel.preAt cd p (dataBytes cd o n) l) cd) Q E := by
  unfold preData
  exact ⟨PartialOrder.rel_refl⟩

@[spec] theorem preArray_spec (p : Precompile) (a : Array Nat) (s n l : Nat) (Q : Option Nat → Call → Prop) :
    Triple (preArray p a s n l : Surface.Pure _) (fun cd => Q (Kernel.preAt cd p (arrBytes a s n 32) l) cd) Q E := by
  unfold preArray
  exact ⟨PartialOrder.rel_refl⟩

@[spec] theorem expect_spec (x : Option α) (e : List Nat) (Q : α → Call → Prop) :
    Triple (expect x e : Pure α)
      (wp (match x with | some a => ret a | none => fail e : Pure α) Q E) Q E := by
  unfold expect ret fail
  cases x <;> exact ⟨PartialOrder.rel_refl⟩

@[spec] theorem caseOption_spec (x : Option α) (no : Pure β) (yes : α → Pure β)
    (Q : β → Call → Prop) :
    Triple (caseOption x no yes) (wp (match x with | some a => yes a | none => no) Q E) Q E := by
  unfold caseOption
  cases x <;> exact ⟨PartialOrder.rel_refl⟩

@[spec] theorem hashPrefix_spec (x o n : Nat) (Q : Nat → Call → Prop) :
    Triple (hashPrefix x o n : Pure Nat)
      (fun cd => Q (keccakBytes cd (wordBytes x ++ dataBytes cd o n)) cd) Q E := by
  unfold hashPrefix
  exact ⟨PartialOrder.rel_refl⟩

@[spec] theorem prePrefix_spec (p : Precompile) (a : Array Nat) (n l : Nat) (Q : Option Nat → Call → Prop) :
    Triple (prePrefix p a n l : Surface.Pure _) (fun cd => Q (Kernel.preAt cd p (prefixBytes a n) l) cd) Q E := by
  unfold prePrefix
  exact ⟨PartialOrder.rel_refl⟩

end Tarn.Core

namespace Tarn.Surface.Checked
open Std.WP Lean.Order

-- On success the result's own bound certifies that the exact Nat value fits.
-- On failure the exception postcondition records both the cause and the panic.
private theorem pack_val {n : Nat} (h : n < 2^256) : (Operand.pack n : U256).val = n :=
  Nat.mod_eq_of_lt h

theorem wsub_val {a b : U256} (h : b.val ≤ a.val) : wsub a.val b.val = a.val - b.val := by
  rw [wsub, Nat.add_sub_assoc h, Nat.add_mod_left]
  exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le ..) a.bound)

@[spec] theorem add_spec (a b : U256) :
    Triple (add a b : May U256) True (fun r => r.val = a.val + b.val)
      (fun e => e = panicPayload 0x11 ∧ 2^256 ≤ a.val + b.val) := by
  refine ⟨?_⟩
  intro _
  unfold add
  simp only [Operand.val]
  split
  · rename_i h
    refine ⟨rfl, ?_⟩
    unfold wadd at h
    omega
  · rename_i h
    change (Operand.pack (wadd a.val b.val) : U256).val = _
    rw [wadd, pack_val (Nat.mod_lt _ (by decide))]
    unfold wadd at h
    have := b.bound
    omega

@[spec] theorem sub_spec (a b : U256) :
    Triple (sub a b : May U256) True (fun r => b.val ≤ a.val ∧ r.val = a.val - b.val)
      (fun e => e = panicPayload 0x11 ∧ a.val < b.val) := by
  refine ⟨?_⟩
  intro _
  unfold sub
  simp only [Operand.val]
  split
  · exact ⟨rfl, by assumption⟩
  · rename_i h
    have le := Nat.le_of_not_lt h
    refine ⟨le, ?_⟩
    rw [wsub_val le]
    exact pack_val (Nat.lt_of_le_of_lt (Nat.sub_le ..) a.bound)

private theorem mul_guard (a b : U256) :
    (wand (wiszero (wiszero a.val)) (wiszero (weq (wdiv (wmul a.val b.val) a.val) b.val)) ≠ 0) ↔
      2^256 ≤ a.val * b.val := by
  by_cases ha : a.val = 0
  · simp [ha, wiszero, wand, Nat.zero_and]
  have ha' := Nat.pos_of_ne_zero ha
  by_cases h : a.val * b.val < 2^256
  · simp [wiszero, ha, weq, wdiv, wmul, Nat.mod_eq_of_lt h, Nat.mul_div_cancel_left _ ha',
      wand, Nat.not_le_of_lt h]
  -- After overflow, dividing the wrapped product cannot recover the multiplier.
  have ne : (a.val * b.val % 2^256) / a.val ≠ b.val := by
    intro eq
    have le := Nat.div_mul_le_self (a.val * b.val % 2^256) a.val
    rw [eq, Nat.mul_comm b.val] at le
    exact h (Nat.lt_of_le_of_lt le (Nat.mod_lt _ (by decide)))
  simp [wiszero, ha, weq, wdiv, wmul, ne, Nat.le_of_not_lt h]
  decide

@[spec] theorem mul_spec (a b : U256) :
    Triple (mul a b : May U256) True (fun r => r.val = a.val * b.val)
      (fun e => e = panicPayload 0x11 ∧ 2^256 ≤ a.val * b.val) := by
  refine ⟨?_⟩
  intro _
  unfold mul
  simp only [Operand.val, mul_guard]
  split
  · exact ⟨rfl, by assumption⟩
  · rename_i h
    have lt := Nat.lt_of_not_ge h
    change (Operand.pack (wmul a.val b.val) : U256).val = _
    rw [wmul, Nat.mod_eq_of_lt lt, pack_val lt]

@[spec] theorem div_spec (a b : U256) :
    Triple (div a b : May U256) True (fun r => b.val ≠ 0 ∧ r.val = a.val / b.val)
      (fun e => e = panicPayload 0x12 ∧ b.val = 0) := by
  refine ⟨?_⟩
  intro _
  unfold div
  simp only [Operand.val]
  split
  · exact ⟨rfl, by assumption⟩
  · rename_i h
    refine ⟨h, ?_⟩
    rw [wdiv, ite_eq_right h]
    exact pack_val (Nat.lt_of_le_of_lt (Nat.div_le_self ..) a.bound)

@[spec] theorem mod_spec (a b : U256) :
    Triple (mod a b : May U256) True (fun r => b.val ≠ 0 ∧ r.val = a.val % b.val)
      (fun e => e = panicPayload 0x12 ∧ b.val = 0) := by
  refine ⟨?_⟩
  intro _
  unfold mod
  simp only [Operand.val]
  split
  · exact ⟨rfl, by assumption⟩
  · rename_i h
    refine ⟨h, ?_⟩
    rw [wmod, ite_eq_right h]
    exact pack_val (Nat.lt_of_le_of_lt (Nat.mod_le ..) a.bound)

-- The frontend calls the overloaded operations through Arithmetic.
variable (a b : U256) (Q : U256 → Prop) (E : List Nat → Prop)

@[spec] theorem Arithmetic.add_spec :
    Triple (Arithmetic.add a b) (wp (Checked.add a b : May U256) Q E) Q E :=
  ⟨PartialOrder.rel_refl⟩

@[spec] theorem Arithmetic.sub_spec :
    Triple (Arithmetic.sub a b) (wp (Checked.sub a b : May U256) Q E) Q E :=
  ⟨PartialOrder.rel_refl⟩

@[spec] theorem Arithmetic.mul_spec :
    Triple (Arithmetic.mul a b) (wp (Checked.mul a b : May U256) Q E) Q E :=
  ⟨PartialOrder.rel_refl⟩

@[spec] theorem Arithmetic.div_spec :
    Triple (Arithmetic.div a b) (wp (Checked.div a b : May U256) Q E) Q E :=
  ⟨PartialOrder.rel_refl⟩

@[spec] theorem Arithmetic.mod_spec :
    Triple (Arithmetic.mod a b) (wp (Checked.mod a b : May U256) Q E) Q E :=
  ⟨PartialOrder.rel_refl⟩

end Tarn.Surface.Checked
