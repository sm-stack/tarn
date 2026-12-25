/- An invariant of a contract that calls others in the middle of a method. It
   has to hold at each such call, when the callee may call back, and where the
   method ends, but not in between. `Does I cd P x Q` says this of a part of a
   method, by what is known of the state before and after it, so that long
   methods are proved in parts and a part that several share is proved once.

   `tx_vc` goes through a part step by step, by the rules below and those that
   it is given. What it leaves are claims about states and words: that `I` holds
   at each call and each end. `Reenter` then turns `Preserves I` into an
   assumption about callees that says nothing of `I`.

   No statement of a contract reads this file and compilation does not use it. -/
import Tarn.Tx.Frame
import Tarn.Tx.Reenter
import Tarn.Tx.Spec.May
import Lean.LabelAttribute

namespace Tarn.Tx
open Surface

/-- What a run leaves, said of less. -/
theorem Run.wp.leaves {allowed : Allowed} {r : Run} {P Q : Own → Prop} (h : r.wp allowed (Leaves P))
    (f : ∀ s, P s → Q s) : r.wp allowed (Leaves Q) :=
  Run.wp_mono (fun _ _ _ h => h) (fun x h => by cases x <;> first | exact f _ h | trivial) h

/-- A part of a method that starts with `P` ends with `Q`, whatever follows,
    or the method ends there and keeps `I`. A call of another contract asks for
    `I` and gets it back. -/
def Does {α : Type} (I : Own → Prop) (cd : TxCall) (P : Own → Prop) (x : Tx α) (Q : α → Own → Prop) : Prop :=
  ∀ s, P s → ∀ k : α → Tx (List Nat), (∀ a t, Q a t → Run.wp (Preserves I) (k a cd t) (Leaves I)) →
    Run.wp (Preserves I) ((x >>= k) cd s) (Leaves I)

namespace Does
variable {α β : Type} {I : Own → Prop} {cd : TxCall} {P : Own → Prop} {Q : α → Own → Prop} {T : β → Own → Prop}
  {x : Tx α}

theorem done {a : α} (h : ∀ s, P s → Q a s) : Does I cd P (pure a) Q := fun s p _ goes => goes _ _ (h s p)
theorem weaken {P' : Own → Prop} (h : Does I cd P x Q) (p : ∀ s, P' s → P s) : Does I cd P' x Q := fun s q =>
    h s (p s q)
/-- What is known of the state may name the state itself. -/
theorem enter {R : Own → Own → Prop} (h : ∀ s, P s → Does I cd (R s) x Q) (self : ∀ s, P s → R s s) :
    Does I cd P x Q := fun s p => h s p s (self s p)
/-- The last action of a part. -/
theorem last (h : Does I cd P (x >>= pure) Q) : Does I cd P x Q := by rwa [Tx.bind_pure] at h
theorem bind {f : α → Tx β} (h : Does I cd P x Q) (g : ∀ a, Does I cd (Q a) (f a) T) : Does I cd P (x >>= f) T :=
  fun s p _ goes => Run.wp_bind.mpr (h s p _ fun a t q => g a t q _ goes)
/-- A step that leaves the state as it is, and what a value that it answers
    with says of the state it was asked in. -/
theorem learn {f : α → Tx β} {φ : α → Prop} (h : ∀ s, P s → (∃ a, φ a ∧ x cd s = .pure a s) ∨
    (∃ e, x cd s = .reverts e) ∨ x cd s = .halts) (g : ∀ a, φ a → Does I cd P (f a) T) :
    Does I cd P (x >>= f) T := fun s p k goes => by
  rw [Tx.bind_assoc, Tx.bind_apply]
  rcases h s p with ⟨a,q,e⟩ | ⟨e,e'⟩ | e
  · rw [e]; exact g a q s p k goes
  · rw [e']; trivial
  · rw [e]; trivial
theorem yields {f : α → Tx β} {φ : α → Prop} (h : Yields x φ) (g : ∀ a, φ a → Does I cd P (f a) T) :
    Does I cd P (x >>= f) T := learn (fun s _ => h cd s) g
theorem step {f : α → Tx β} [h : OnlyReads x] (g : ∀ a, Does I cd P (f a) T) : Does I cd P (x >>= f) T := yields
    h.ends fun a _ => g a
theorem req {b : Bool} {e : List Nat} {f : Unit → Tx β} (g : b = true → Does I cd P (f ()) T) :
    Does I cd P (Core.req b e >>= f) T := fun s p k goes =>
  Run.wp_bind.mpr (Run.wp_req.mpr ⟨fun t => g t s p k goes,fun _ => trivial⟩)
/-- A check that one word is no more than another. -/
theorem reqLe {a b : U256} {e : List Nat} {f : Unit → Tx β} (g : a.val ≤ b.val → Does I cd P (f ()) T) :
    Does I cd P (Core.req (decide (a ≤ b)) e >>= f) T := .req fun h => g (of_decide_eq_true h)
theorem ite {p : Prop} [Decidable p] {y : Tx α} {f : α → Tx β} (h : p → Does I cd P (x >>= f) T)
    (g : ¬ p → Does I cd P (y >>= f) T) : Does I cd P ((if p then x else y) >>= f) T := by
  split
  · exact h ‹_›
  · exact g ‹_›
theorem fork {p : Prop} [Decidable p] {y : Tx α} (h : p → Does I cd P x Q) (g : ¬ p → Does I cd P y Q) :
    Does I cd P (if p then x else y) Q := by
  split
  · exact h ‹_›
  · exact g ‹_›
theorem assoc {γ : Type} {f : α → Tx β} {g : β → Tx γ} {T : γ → Own → Prop}
    (h : Does I cd P (x >>= fun a => f a >>= g) T) : Does I cd P ((x >>= f) >>= g) T := by rwa [Tx.bind_assoc]
theorem known {a : α} {f : α → Tx β} (h : Does I cd P (f a) T) : Does I cd P (pure a >>= f) T := h

/-- A step whose outcome is known, by what is known of the state. -/
theorem find {φ : α → Prop} {f : α → Tx β} (e : ∀ s, P s → ∃ a, φ a ∧ x cd s = .pure a s)
    (g : ∀ a, φ a → Does I cd P (f a) T) : Does I cd P (x >>= f) T := learn (fun s p => .inl (e s p)) g
/-- The same where the state does not matter. -/
theorem look {v : α} {f : α → Tx β} (e : ∀ s, x cd s = .pure v s) (g : Does I cd P (f v) T) :
    Does I cd P (x >>= f) T := fun s p k goes => by
  rw [Tx.bind_assoc, Tx.bind_apply, e]; exact g s p k goes
theorem sender {f : Nat → Tx β} (g : Does I cd P (f cd.sender) T) : Does I cd P (caller >>= f) T :=
  look (fun _ => rfl) g
theorem hash {xs : List (Nat × Nat × Nat)} {f : Nat → Tx β} (g : Does I cd P (f (keccakOf cd.toCall xs)) T) :
    Does I cd P (Core.hashPacked xs >>= f) T := look (fun _ => by unfold Core.hashPacked; rfl) g
/-- The word of a slot, which it still has after steps that read. -/
theorem theSlot {q : Nat} {x : Tx U256} {f : U256 → Tx β}
    (e : ∀ s, x cd s = .pure ⟨s.slot q % W,Nat.mod_lt _ (by decide)⟩ s)
    (g : ∀ x, Does I cd (fun s => P s ∧ s.slot q % W = x.val) (f x) T) : Does I cd P (x >>= f) T := fun s p k
        goes => by
  rw [Tx.bind_assoc, Tx.bind_apply, e]; exact g _ s ⟨p,rfl⟩ k goes

/-! Writes. -/

theorem write {q v : Nat} {f : Unit → Tx β} {P' : Own → Prop} (h : ∀ s, P s → P' (s.sstore q v))
    (g : Does I cd P' (f ()) T) : Does I cd P (sstore q v >>= f) T := fun s p k goes =>
  Run.wp_bind.mpr (Run.wp_sstore.mpr ⟨fun _ => trivial,fun _ => g _ (h s p) k goes⟩)
/-- A field that shares its slot. -/
theorem pack {P' : Own → Prop} {q : Nat} {v : U256 → Nat} {f : Unit → Tx β}
    (h : ∀ s, P s → P' (s.sstore q (v ⟨s.slot q % W,Nat.mod_lt _ (by decide)⟩))) (g : Does I cd P' (f ()) T) :
    Does I cd P ((readSlot q >>= fun old => sstore q (v old)) >>= f) T := fun s p k goes =>
  Run.wp_bind.mpr (Run.wp_bind.mpr (Run.wp_readSlot.mpr (Run.wp_sstore.mpr
    ⟨fun _ => trivial,fun _ => g _ (h s p) k goes⟩)))
theorem log {ts ds : List Nat} {f : Unit → Tx β} {P' : Own → Prop} (h : ∀ s l, P s → P' (s.emit l))
    (g : Does I cd P' (f ()) T) : Does I cd P (logWords ts ds >>= f) T := fun s p k goes =>
  Run.wp_bind.mpr (Run.wp_emit.mpr ⟨fun _ => trivial,fun _ => g _ (h s _ p) k goes⟩)

/-! Other contracts. -/

/-- A call finds `I` and leaves it. All else that was known is gone. -/
theorem call {a v g : Nat} {i : List Nat} {f : Bool × List Nat → Tx β} (holds : ∀ s, P s → I s)
    (h : ∀ r, Does I cd I (f r) T) : Does I cd P (Tx.call a v g i >>= f) T := fun s p k goes => by
  simp only [tx_wp]
  exact fun _ => ⟨fun _ _ => h _ s (holds s p) k goes,fun _ _ _ back => h _ _ (back (holds s p)) k goes⟩
theorem gas {f : Nat → Tx β} (h : ∀ r, Does I cd P (f r) T) : Does I cd P (Tx.gas >>= f) T :=
  fun s p k goes _ _ => h _ s p k goes
theorem codeSize {a : Nat} {f : Nat → Tx β} (h : ∀ r, Does I cd P (f r) T) :
    Does I cd P (Tx.codeSize a >>= f) T := fun s p k goes _ _ => h _ s p k goes
theorem static {a g : Nat} {i : List Nat} {f : Bool × List Nat → Tx β} (h : ∀ r, Does I cd P (f r) T) :
    Does I cd P (Tx.static a g i >>= f) T := fun s p k goes _ _ => h _ s p k goes
/-- A view of another contract. -/
theorem query {x : Query α} {f : α → Tx β} (h : ∀ r, Does I cd P (f r) T) : Does I cd P (liftM x >>= f) T :=
  fun s p k goes => by
  have (r : Asking α) : Run.wp (Preserves I) (Run.bind (r.run s) fun a => (f a >>= k) cd) (Leaves I) := by
    induction r with
    | ok a => exact h a s p k goes
    | error => trivial
    | halts => trivial
    | ask q reads next ih => exact fun a _ => ih a
  rw [Tx.bind_assoc]
  exact this (x cd s)

/-! ### A whole method -/

theorem run {x : Tx (List Nat)} {s : Own} (h : Does I cd I x fun _ => I) (i : I s) :
    Run.wp (Preserves I) (x cd s) (Leaves I) := by
  have := h s i pure fun _ _ p => p
  rwa [Tx.bind_pure] at this
/-- A method that returns nothing. -/
theorem quiet {x : Tx Unit} {s : Own} (h : Does I cd I x fun _ => I) (i : I s) :
    Run.wp (Preserves I) (External.quiet x cd s) (Leaves I) := h s i (fun _ => pure []) fun _ _ p => p
/-- A method that only reads. -/
theorem reads {x : Tx (List Nat)} [q : OnlyReads x] {s : Own} (i : I s) : Run.wp (Preserves I) (x cd s) (Leaves I) := by
  rcases q.ends cd s with ⟨a,_,e⟩ | ⟨e,e'⟩ | e
  · rw [e]; exact i
  · rw [e']; trivial
  · rw [e]; trivial
end Does

/-- A theorem that `tx_vc` tries at every step: how a contract names its slots,
    and what its getters and setters do to what is known. It is about
    `Does I cd P (x >>= f) T`, and its explicit premises are where the walk
    goes on. Or it is a `Yields x P`, which says what a computation answers. -/
register_label_attr tx_vc_rule

open Lean Meta Elab Tactic in
/-- The first theorem marked `tx_vc_rule` that fits. -/
elab "tx_vc_marked" : tactic => do
  for rule in ← labelled `tx_vc_rule do
    let says ← forallTelescope (← getConstInfo rule).type fun _ says => return says.getAppFn.constName?
    let step ← if says == some ``Yields then `(tactic| refine Does.yields $(mkCIdent rule) ?_)
      else `(tactic| apply $(mkCIdent rule))
    if ← tryTactic (evalTactic (← `(tactic| (with_reducible $step:tactic) <;> intros))) then return
  throwError "no marked rule fits"

/-- Goes through a part of a method by what stands first. `tx_vc [r, ..]` tries
    the given rules, then the theorems marked `tx_vc_rule` and then those of
    `Does`. What is given here is what one method alone needs, such as a part
    that was proved: a term with `?_` where the walk goes on. A goal stays
    where no rule fits. -/
syntax "tx_vc" (" [" term,* "]")? : tactic

macro_rules
  | `(tactic| tx_vc) => `(tactic| tx_vc [])
  | `(tactic| tx_vc [$ts,*]) => do
    let given ← ts.getElems.mapM fun t => `(Lean.Parser.Tactic.tacticSeq| with_reducible refine $t)
    let given ← if given.isEmpty then `(tactic| fail) else `(tactic| first $[| $given]*)
    `(tactic| repeat' first
      | with_reducible refine Does.known ?_
      | with_reducible refine Does.assoc ?_
      | $given:tactic
      | tx_vc_marked
      | with_reducible refine Does.ite (fun _ => ?_) (fun _ => ?_)
      | with_reducible refine Does.fork (fun _ => ?_) (fun _ => ?_)
      | with_reducible refine Does.yields Yields.add fun _ _ => ?_
      | with_reducible refine Does.yields Yields.sub fun _ _ => ?_
      | with_reducible refine Does.gas fun _ => ?_
      | with_reducible refine Does.codeSize fun _ => ?_
      | with_reducible refine Does.query fun _ => ?_
      | with_reducible refine Does.static fun _ => ?_
      | with_reducible refine Does.call ?_ fun _ => ?_
      | with_reducible refine Does.reqLe fun _ => ?_
      | with_reducible refine Does.req fun _ => ?_
      | refine Does.step fun _ => ?_
      | refine Does.done ?_
      | dsimp only)

/-- Claims about words, joined by `∧`. Each goes to `omega` by itself, which
    for all at once would take `Classical.choice`. -/
macro "tx_sums" : tactic => `(tactic| ((repeat' refine And.intro ?_ ?_) <;> first | omega | trivial))

/-- What the steps found under the premise `h`, now that it holds. -/
macro "tx_given " h:ident : tactic => `(tactic| (
  have on := eq_true $h
  simp only [on, forall_const] at *
  try dsimp only at *))

end Tarn.Tx
