/- What the steps of a method that read and compute hand on, for a Spec.
   `Yields x P` says of every state that `x` leaves it as it is and answers with
   a value that `P` holds of, or that the method ends in a revert or a halt.
   `Ran` has the same steps where they go through, with the exact value. The
   checked operators have both forms, and so does `x * y / d` in 256 bits, the
   step of a fixed-point product or quotient, rounded either way.

   No statement of a contract reads this file and compilation does not use it. -/
import Tarn.Tx.DynamicProof
import Tarn.Tx.Rules

namespace Tarn.Tx
open Surface

/-- `x` leaves the state as it is and answers with a value that `P` holds of,
    or it reverts or halts. -/
def Yields {α : Type} (x : Tx α) (P : α → Prop) : Prop :=
  ∀ cd s, (∃ a, P a ∧ x cd s = .pure a s) ∨ (∃ e, x cd s = .reverts e) ∨ x cd s = .halts

/-- `x` only reads. The instances find this of what a source builds from the
    actions that do, once the names that it gave them are opened. -/
class OnlyReads {α : Type} (x : Tx α) : Prop where
  ends : Yields x fun _ => True

namespace Yields
variable {α β : Type} {x : Tx α} {P : α → Prop} {Q : β → Prop} {a b c : U256}

theorem bind {f : α → Tx β} (h : Yields x P) (g : ∀ a, P a → Yields (f a) Q) : Yields (x >>= f) Q := fun cd s => by
  rw [Tx.bind_apply]
  rcases h cd s with ⟨a,p,e⟩ | ⟨e,e'⟩ | e
  · rw [e]; exact g a p cd s
  · rw [e']; exact .inr (.inl ⟨_,rfl⟩)
  · rw [e]; exact .inr (.inr rfl)
theorem step {f : α → Tx β} [h : OnlyReads x] (g : ∀ a, Yields (f a) Q) : Yields (x >>= f) Q := h.ends.bind fun a _ => g a
theorem done {a : α} (h : P a) : Yields (pure a : Tx α) P := fun _ _ => .inl ⟨a,h,rfl⟩
theorem mono {P' : α → Prop} (h : Yields x P) (g : ∀ a, P a → P' a) : Yields x P' := fun cd s =>
  (h cd s).imp_left fun ⟨a,p,e⟩ => ⟨a,g a p,e⟩
theorem req {b : Bool} {e : List Nat} {f : Unit → Tx β} (g : b = true → Yields (f ()) Q) :
    Yields (Core.req b e >>= f) Q :=
  bind (P := fun _ => b = true) (fun cd s => by
    unfold Core.req
    cases b
    · exact .inr (.inl ⟨_,rfl⟩)
    · exact .inl ⟨(),rfl,rfl⟩) fun _ h => g h
theorem reverts {e : List Nat} : Yields (throw e : Tx α) P := fun _ _ => .inr (.inl ⟨e,rfl⟩)
theorem ite {p : Prop} [Decidable p] {y : Tx α} (h : p → Yields x P) (g : ¬ p → Yields y P) :
    Yields (if p then x else y) P := by
  split
  · exact h ‹_›
  · exact g ‹_›

/-! ### Checked arithmetic -/

theorem add : Yields (liftM (a + b) : Tx U256) fun c => c.val = a.val + b.val := by
  rw [Link.add_checked, Checked.add_eq]
  split
  · exact .done rfl
  · exact .reverts
theorem sub : Yields (liftM (a - b) : Tx U256) fun c => b.val ≤ a.val ∧ c.val = a.val - b.val := by
  rw [Link.sub_checked, Checked.sub_eq]
  exact .ite (fun le => .done ⟨le,rfl⟩) fun _ => .reverts
theorem mul : Yields (liftM (a * b) : Tx U256) fun c => c.val = a.val * b.val := by
  rw [Link.mul_checked, Checked.mul_eq]
  split
  · exact .done rfl
  · exact .reverts
theorem div : Yields (liftM (a / b) : Tx U256) fun c => c.val = a.val / b.val := by
  rw [Link.div_checked, Checked.div_eq]
  exact .ite (fun _ => .reverts) fun _ => .done rfl

/-- `a * b / c`, rounded down. -/
theorem mulDivDown : Yields ((liftM (a * b) : Tx U256) >>= fun p => liftM (p / c)) fun d =>
    d.val = a.val * b.val / c.val :=
  mul.bind fun _ e => e ▸ div
/-- `a * b / c`, rounded up. -/
theorem mulDivUp : Yields ((liftM (a * b) : Tx U256) >>= fun p => (liftM (c - (1 : U256)) : Tx U256) >>= fun r =>
      (liftM (p + r) : Tx U256) >>= fun n => liftM (n / c)) fun d =>
    d.val = (a.val * b.val + (c.val - 1)) / c.val :=
  mul.bind fun _ e => sub.bind fun _ f => add.bind fun _ g => e ▸ f.2 ▸ g ▸ div
end Yields

namespace OnlyReads
variable {α β : Type} {x : Tx α}
instance bind {f : α → Tx β} [h : OnlyReads x] [g : ∀ a, OnlyReads (f a)] : OnlyReads (x >>= f) := ⟨Yields.step fun a =>
    (g a).ends⟩
instance branch {p : Prop} [Decidable p] {y : Tx α} [h : OnlyReads x] [g : OnlyReads y] : OnlyReads (if p then x else y) := by
  split <;> assumption
instance {a : α} : OnlyReads (pure a : Tx α) := ⟨.done trivial⟩
instance {e : List Nat} : OnlyReads (throw e : Tx α) := ⟨.reverts⟩
instance {b : Bool} {e : List Nat} : OnlyReads (Core.req b e : Tx Unit) := by unfold Core.req; infer_instance
instance view {v : View α} : OnlyReads v.toTx := ⟨fun cd s => (View.preserves v cd s).imp (fun ⟨a,e⟩ =>
    ⟨a,trivial,e⟩) .inl⟩
instance {v : View α} : OnlyReads (liftM v : Tx α) := view
instance {v : May α} : OnlyReads (liftM v : Tx α) := view (v := liftM v)
instance {q : Nat} : OnlyReads (sload q) := ⟨fun _ _ => .inl ⟨_,trivial,rfl⟩⟩
instance {q : Nat} : OnlyReads (tload q) := ⟨fun _ _ => .inl ⟨_,trivial,rfl⟩⟩
instance {q : Nat} : OnlyReads (readSlot q) := ⟨fun _ _ => .inl ⟨_,trivial,rfl⟩⟩
instance {ks : List Nat} {b : Nat} : OnlyReads (mappingSlot ks b) := ⟨fun _ _ => .inl ⟨_,trivial,rfl⟩⟩
instance : OnlyReads caller := ⟨fun _ _ => .inl ⟨_,trivial,rfl⟩⟩
instance : OnlyReads address := ⟨fun _ _ => .inl ⟨_,trivial,rfl⟩⟩
instance : OnlyReads received := ⟨fun _ _ => .inl ⟨_,trivial,rfl⟩⟩
instance {d : List Nat} : OnlyReads (replySize d) := ⟨fun _ _ => .inl ⟨_,trivial,rfl⟩⟩
instance {d : List Nat} {n : Nat} : OnlyReads (replyWord d n) := ⟨fun cd s => by
  unfold replyWord; split; exact .inl ⟨_,trivial,rfl⟩; exact .inr (.inr rfl)⟩
instance {d : List Nat} : OnlyReads (bubble d : Tx α) := ⟨fun _ _ => .inr (.inl ⟨_,rfl⟩)⟩
instance {r : Bool × List Nat} : OnlyReads (succeed r) := by unfold succeed; infer_instance
instance {f : Call → α} : OnlyReads (MonadTarn.readCall f : Tx α) := ⟨fun _ _ => .inl ⟨_,trivial,rfl⟩⟩
instance {xs : List (Nat × Nat × Nat)} : OnlyReads (Core.hashPacked xs : Tx Nat) := by
  unfold Core.hashPacked; infer_instance
instance {n o l : Nat} {xs : List Nat} : OnlyReads (Tx.packed n xs o l) := ⟨fun _ _ => .inl ⟨_,trivial,rfl⟩⟩
instance {n : Nat} {xs : List Nat} {b : CallBytes} : OnlyReads (Tx.forward n xs b) := by
  unfold Tx.forward; infer_instance
instance {h v r t : Nat} : OnlyReads (Tx.recover h v r t) := ⟨fun cd s => by
  unfold Tx.recover; split; exact .inr (.inl ⟨_,rfl⟩); exact .inl ⟨_,trivial,rfl⟩⟩
/-- A `for` whose turns only read. -/
instance loop {σ : Type} {r : Std.Legacy.Range} {init : σ} {f : Nat → σ → Tx (ForInStep σ)}
    [turn : ∀ i a, OnlyReads (f i a)] : OnlyReads (forIn (m := Tx) r init f) := by
  suffices go : ∀ (g : Nat → σ → Tx (ForInStep σ)), (∀ i a, OnlyReads (g i a)) → ∀ n a, OnlyReads (turns g n a) by
    show OnlyReads (Core.forLoop ..)
    unfold Core.forLoop
    refine go _ (fun _ _ => bind (h := bind (g := ?_)) (g := ?_)) _ _ <;> rintro (_ | _) <;> infer_instance
  intro g each n
  induction n with
  | zero => exact fun a => inferInstanceAs (OnlyReads (pure a : Tx σ))
  | succ n ih =>
    intro a
    refine bind (h := each _ a) (g := ?_)
    rintro (b | b)
    · exact inferInstanceAs (OnlyReads (pure b : Tx σ))
    · exact ih b
/-- An answer of an array of words is whole words. -/
instance {ws : List Nat} : OnlyReads (returnBytes (encoded [.ofWords ws])) := ⟨fun _ _ => by
  have whole : (encoded [.ofWords ws]).length % 32 = 0 := by
    rw [array_answer, wordsBytes_length]
    exact Nat.mul_mod_right ..
  exact .inl ⟨_,trivial,ite_eq_left whole⟩⟩
end OnlyReads

/-! ### Steps that go through -/

namespace Ran
variable {α β : Type} {allowed : Allowed} {post : Resolved → Prop} {cd : TxCall} {s t : Own} {a b c : U256}

theorem next {x : Tx α} {f : α → Tx β} {v : α} (e : x cd s = .pure v t) : (x >>= f) cd s = f v cd t := by
  rw [Tx.bind_apply, e]; rfl
/-- A claim about a method goes past a step whose outcome is known. -/
theorem wp {x : Tx α} {k : α → Tx (List Nat)} {v : α} (e : x cd s = .pure v t)
    (h : Run.wp allowed (k v cd t) post) : Run.wp allowed ((x >>= k) cd s) post := by rw [next e]; exact h
theorem stopped {x : Tx α} {f : α → Tx β} {e : List Nat} (h : x cd s = .reverts e) :
    (x >>= f) cd s = .reverts e := by rw [Tx.bind_apply, h]; rfl

theorem passes {b : Bool} {e : List Nat} (h : b = true) : (Core.req b e : Tx Unit) cd s = .pure () s := by
  subst h; unfold Core.req; rfl
theorem refuses {b : Bool} {e : List Nat} (h : b = false) : (Core.req b e : Tx Unit) cd s = .reverts e := by
  subst h; unfold Core.req; rfl

theorem add (h : a.val + b.val < W) : (liftM (a + b) : Tx U256) cd s = .pure ⟨a.val + b.val,h⟩ s := by
  rw [Link.add_checked, Checked.add_eq]
  exact congrFun (congrFun (dite_eq_left (show a.val + b.val < 2^256 from h)) cd) s
theorem sub (h : b.val ≤ a.val) : (liftM (a - b) : Tx U256) cd s = .pure ⟨a.val - b.val,Checked.sub_lt a b⟩ s := by
  rw [Link.sub_checked, Checked.sub_eq, ite_eq_left h]; rfl
theorem mul (h : a.val * b.val < W) : (liftM (a * b) : Tx U256) cd s = .pure ⟨a.val * b.val,h⟩ s := by
  rw [Link.mul_checked, Checked.mul_eq]
  exact congrFun (congrFun (dite_eq_left (show a.val * b.val < 2^256 from h)) cd) s
theorem div (h : b.val ≠ 0) : (liftM (a / b) : Tx U256) cd s = .pure ⟨a.val / b.val,Checked.div_lt a b⟩ s := by
  rw [Link.div_checked, Checked.div_eq, ite_eq_right h]; rfl
theorem mulDivDown (h : a.val * b.val < W) (d : c.val ≠ 0) :
    ((liftM (a * b) : Tx U256) >>= fun p => (liftM (p / c) : Tx U256)) cd s =
      .pure ⟨a.val * b.val / c.val,Nat.lt_of_le_of_lt (Nat.div_le_self ..) h⟩ s := by
  rw [next (mul h), div d]
theorem mulDivUp (h : a.val * b.val + (c.val - 1) < W) (d : c.val ≠ 0) :
    ((liftM (a * b) : Tx U256) >>= fun p => (liftM (c - (1 : U256)) : Tx U256) >>= fun r =>
      (liftM (p + r) : Tx U256) >>= fun n => (liftM (n / c) : Tx U256)) cd s =
      .pure ⟨(a.val * b.val + (c.val - 1)) / c.val,Nat.lt_of_le_of_lt (Nat.div_le_self ..) h⟩ s := by
  rw [next (mul (Nat.lt_of_le_of_lt (Nat.le_add_right ..) h)),
    next (sub (show (1 : U256).val ≤ c.val from Nat.pos_of_ne_zero d)), next (add h), div d]
  rfl

/-! Writes, in a frame that may write. -/

theorem store {q v : Nat} (live : cd.static = false) : sstore q v cd s = .pure () (s.sstore q v) := by
  unfold sstore write; rw [live]; rfl
theorem log {ts ds : List Nat} (live : cd.static = false) :
    logWords ts ds cd s = .pure () (s.emit ⟨ts,wordsBytes ds⟩) := by
  unfold logWords Tx.emit write; rw [live]; rfl
/-- A field that shares its slot and takes no more than `most`. -/
theorem pack {q shift keep most v : Nat} (live : cd.static = false) (h : v ≤ most) :
    (Core.req (decide (v ≤ most)) [] >>= fun _ => readSlot q >>= fun old =>
        sstore q (withField shift keep old.val v)) cd s =
      .pure () (s.sstore q (withField shift keep (s.slot q % W) v)) := by
  rw [next (passes (decide_eq_true h))]
  exact (next (v := (⟨s.slot q % W,Nat.mod_lt _ (by decide)⟩ : U256)) (t := s) rfl).trans (store live)
end Ran

end Tarn.Tx
