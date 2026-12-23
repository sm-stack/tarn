/- `Std.WP` triples for `Tx` actions, so that `vcgen` can walk one. An
   experiment: no Spec of a project uses it yet. Every rule here is a rule of
   `Rules` in another form and proves nothing new: `wp` of an action is what
   `Run.wp` owes whatever follows it.

   A `Triple` is a tool of a proof and never a final claim. It takes the
   allowed answers from an instance, which its statement does not show. State
   a claim as `Run.wp allowed ..` and get it from a triple by `runTriple`.

   The exceptional postcondition ranges over `Resolved`, so it can speak of a
   SELFDESTRUCT. Questions and loops have no triple. Like `Tarn.Spec` this
   depends on `Classical.choice` through `Std.WP`, and `Rules` does not. -/
import Tarn.Tx.Rules
import Std.WP

namespace Tarn.Tx
open Surface Std.WP Lean.Order

/-- The answers that triples range over. Give an instance before a proof:
    `instance : Answered := ⟨Locked 0⟩`. -/
class Answered where
  allowed : Allowed

/-- An end other than a return of words. A return of raw bytes counts here
    too, though it commits: an action that goes on cannot end in one. -/
def Resolved.Unreturned : Resolved → Prop
  | .returns .. => False
  | _ => True

variable {α β : Type} [Answered]

/-- `Q` is owed by a return of the action and `E` by any other end. -/
instance tripleTx : WP (Tx α) α (TxCall → Own → Prop) (Resolved → Prop) where
  trans x := ⟨fun Q E cd s => ∀ (k : α → Tx (List Nat)) (post : Resolved → Prop),
    (∀ r, r.Unreturned → E r → post r) → (∀ a t, Q a cd t → Run.wp Answered.allowed (k a cd t) post) →
    Run.wp Answered.allowed ((x >>= k) cd s) post⟩
  trans_monotone _ := fun _ _ _ _ he hq cd _ h k post fails goes =>
    h k post (fun r f e => fails r f (he r e)) fun a t q => goes a t (hq a cd t q)

variable {Q : α → TxCall → Own → Prop} {E : Resolved → Prop}

private theorem shell {x : Tx α} {P : TxCall → Own → Prop}
    (h : ∀ cd s (k : α → Tx (List Nat)) post, P cd s → (∀ r, r.Unreturned → E r → post r) →
      (∀ a t, Q a cd t → Run.wp Answered.allowed (k a cd t) post) →
      Run.wp Answered.allowed ((x >>= k) cd s) post) : Triple x P Q E :=
  ⟨fun cd s p k post fails goes => h cd s k post p fails goes⟩

/-- What a triple says of an entry. -/
theorem runTriple {x : Tx (List Nat)} {P : TxCall → Own → Prop} {Q : List Nat → TxCall → Own → Prop}
    (h : Triple x P Q E) {cd : TxCall} {s : Own} (p : P cd s) :
    Run.wp Answered.allowed (x cd s) fun
      | .returns out t => Q out cd t
      | r => E r := by
  have w := h.le_wp cd s p pure (fun | .returns out t => Q out cd t | r => E r)
    (fun r f e => by cases r <;> first | exact f.elim | exact e) fun _ _ q => q
  rwa [Tx.bind_pure] at w

/-! Each rule asks for what `Run.wp` of the step comes to. -/

@[spec] theorem pure_triple (a : α) : Triple (pure a : Tx α) (Q a) Q E :=
  shell fun _ _ _ _ p _ goes => Run.wp_pure.mpr (goes _ _ p)

@[spec] theorem throw_triple (e : List Nat) : Triple (throw e : Tx α) (fun _ _ => E (.reverts e)) Q E :=
  shell fun _ _ _ _ p fails _ => Run.wp_throw_bind.mpr (fails _ trivial p)

@[spec] theorem bind_triple (x : Tx α) (f : α → Tx β) (R : β → TxCall → Own → Prop) :
    Triple (x >>= f) (wp x (fun a => wp (f a) R E) E) R E :=
  shell fun _ _ k post p fails goes => Run.wp_bind.mpr (p _ post fails fun _ _ q => q k post fails goes)

@[spec] theorem req_triple (b : Bool) (e : List Nat) (R : Unit → TxCall → Own → Prop) :
    Triple (Core.req b e : Tx Unit)
      (fun cd s => (b = true → R () cd s) ∧ (b = false → E (.reverts e))) R E :=
  shell fun _ _ _ _ p fails goes => Run.wp_req.mpr ⟨fun h => goes _ _ (p.1 h),fun h => fails _ trivial (p.2 h)⟩

@[spec] theorem sload_triple (q : Nat) (R : Nat → TxCall → Own → Prop) :
    Triple (sload q) (fun cd s => R (s.slot q % W) cd s) R E :=
  shell fun _ _ _ _ p _ goes => Run.wp_sload.mpr (goes _ _ p)

@[spec] theorem tload_triple (q : Nat) (R : Nat → TxCall → Own → Prop) :
    Triple (tload q) (fun cd s => R (s.temp q % W) cd s) R E :=
  shell fun _ _ _ _ p _ goes => Run.wp_tload.mpr (goes _ _ p)

@[spec] theorem readSlot_triple (q : Nat) (R : U256 → TxCall → Own → Prop) :
    Triple (readSlot q) (fun cd s => R ⟨s.slot q % W,Nat.mod_lt _ (by decide)⟩ cd s) R E :=
  shell fun _ _ _ _ p _ goes => Run.wp_readSlot.mpr (goes _ _ p)

@[spec] theorem mappingSlot_triple (keys : List Nat) (base : Nat) (R : Nat → TxCall → Own → Prop) :
    Triple (mappingSlot keys base)
      (fun cd s => R (keys.foldl (fun acc key => hashPair cd key acc) base) cd s) R E :=
  shell fun _ _ _ _ p _ goes => Run.wp_mappingSlot.mpr (goes _ _ p)

@[spec] theorem caller_triple (R : Nat → TxCall → Own → Prop) :
    Triple caller (fun cd s => R cd.sender cd s) R E :=
  shell fun _ _ _ _ p _ goes => Run.wp_caller.mpr (goes _ _ p)

@[spec] theorem received_triple (R : U256 → TxCall → Own → Prop) :
    Triple received (fun cd s => R ⟨callValue cd.toCall,Nat.mod_lt _ (by decide)⟩ cd s) R E :=
  shell fun _ _ _ _ p _ goes => Run.wp_received.mpr (goes _ _ p)

/-- Any lifted read. `simp` with `View.bind_eq` opens it further. -/
@[spec] theorem view_triple (v : View α) :
    Triple (MonadLift.monadLift v : Tx α)
      (fun cd s => (∀ a, v cd s = .ok a → Q a cd s) ∧ ∀ e, v cd s = .error e → E (.reverts e)) Q E :=
  shell fun cd s k post p fails goes => by
    change Run.wp _ ((v.toTx >>= k) cd s) post
    rw [Tx.bind_apply,View.toTx]
    cases h : v cd s with
    | ok a => exact goes a s (p.1 a h)
    | error e => exact fails _ trivial (p.2 e h)

section
variable (R : Unit → TxCall → Own → Prop)

@[spec] theorem sstore_triple (q v : Nat) :
    Triple (sstore q v) (fun cd s => (cd.static = true → E .halts) ∧
      (cd.static = false → R () cd (s.sstore q v))) R E :=
  shell fun _ _ _ _ p fails goes => Run.wp_sstore.mpr ⟨fun h => fails _ trivial (p.1 h),fun h => goes _ _ (p.2 h)⟩

@[spec] theorem tstore_triple (q v : Nat) :
    Triple (tstore q v) (fun cd s => (cd.static = true → E .halts) ∧
      (cd.static = false → R () cd (s.tstore q v))) R E :=
  shell fun _ _ _ _ p fails goes => Run.wp_tstore.mpr ⟨fun h => fails _ trivial (p.1 h),fun h => goes _ _ (p.2 h)⟩

@[spec] theorem emit_triple (l : Log) :
    Triple (emit l) (fun cd s => (cd.static = true → E .halts) ∧
      (cd.static = false → R () cd (s.emit l))) R E :=
  shell fun _ _ _ _ p fails goes => Run.wp_emit.mpr ⟨fun h => fails _ trivial (p.1 h),fun h => goes _ _ (p.2 h)⟩
end

@[spec] theorem destroy_triple (a : Nat) :
    Triple (destroy a : Tx α) (fun cd s => (cd.static = true → E .halts) ∧
      (cd.static = false → E (.destroys (a % 2^160) s))) Q E :=
  shell fun _ _ _ _ p fails _ => Run.wp_destroy_bind.mpr
    ⟨fun h => fails _ trivial (p.1 h),fun h => fails _ trivial (p.2 h)⟩

section
variable (a b : U256) (R : U256 → TxCall → Own → Prop)

-- `high` puts these before `view_triple`, whose form they have.
@[spec high] theorem add_triple :
    Triple (MonadLift.monadLift (monadLift (a + b : May U256) : View U256) : Tx U256)
      (fun cd s => (a.val + b.val < W → ∀ c : U256, c.val = a.val + b.val → R c cd s) ∧
        (W ≤ a.val + b.val → E (.reverts (panicPayload 0x11)))) R E :=
  shell fun cd s k post p fails goes => by
    change Run.wp _ (((liftM (a + b : May U256) : Tx U256) >>= k) cd s) post
    rw [Link.add_checked]
    exact Run.wp_checkedAdd.mpr ⟨fun h => goes _ _ (p.1 h _ rfl),fun h => fails _ trivial (p.2 h)⟩

@[spec high] theorem sub_triple :
    Triple (MonadLift.monadLift (monadLift (a - b : May U256) : View U256) : Tx U256)
      (fun cd s => (b.val ≤ a.val → ∀ c : U256, c.val = a.val - b.val → R c cd s) ∧
        (a.val < b.val → E (.reverts (panicPayload 0x11)))) R E :=
  shell fun cd s k post p fails goes => by
    change Run.wp _ (((liftM (a - b : May U256) : Tx U256) >>= k) cd s) post
    rw [Link.sub_checked]
    exact Run.wp_checkedSub.mpr ⟨fun h => goes _ _ (p.1 h _ rfl),fun h => fails _ trivial (p.2 h)⟩

@[spec high] theorem mul_triple :
    Triple (MonadLift.monadLift (monadLift (a * b : May U256) : View U256) : Tx U256)
      (fun cd s => (a.val * b.val < W → ∀ c : U256, c.val = a.val * b.val → R c cd s) ∧
        (W ≤ a.val * b.val → E (.reverts (panicPayload 0x11)))) R E :=
  shell fun cd s k post p fails goes => by
    change Run.wp _ (((liftM (a * b : May U256) : Tx U256) >>= k) cd s) post
    rw [Link.mul_checked]
    exact Run.wp_checkedMul.mpr ⟨fun h => goes _ _ (p.1 h _ rfl),fun h => fails _ trivial (p.2 h)⟩

@[spec high] theorem div_triple :
    Triple (MonadLift.monadLift (monadLift (a / b : May U256) : View U256) : Tx U256)
      (fun cd s => (b.val ≠ 0 → ∀ c : U256, c.val = a.val / b.val → R c cd s) ∧
        (b.val = 0 → E (.reverts (panicPayload 0x12)))) R E :=
  shell fun cd s k post p fails goes => by
    change Run.wp _ (((liftM (a / b : May U256) : Tx U256) >>= k) cd s) post
    rw [Link.div_checked]
    exact Run.wp_checkedDiv.mpr ⟨fun h => goes _ _ (p.1 h _ rfl),fun h => fails _ trivial (p.2 h)⟩

@[spec high] theorem mod_triple :
    Triple (MonadLift.monadLift (monadLift (a % b : May U256) : View U256) : Tx U256)
      (fun cd s => (b.val ≠ 0 → ∀ c : U256, c.val = a.val % b.val → R c cd s) ∧
        (b.val = 0 → E (.reverts (panicPayload 0x12)))) R E :=
  shell fun cd s k post p fails goes => by
    change Run.wp _ (((liftM (a % b : May U256) : Tx U256) >>= k) cd s) post
    rw [Link.mod_checked]
    exact Run.wp_checkedMod.mpr ⟨fun h => goes _ _ (p.1 h _ rfl),fun h => fails _ trivial (p.2 h)⟩
end

end Tarn.Tx
