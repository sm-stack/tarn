/- Weakest preconditions of the ordinary actions, for claims about a source.
   Each rule rewrites `Run.wp` of an action and what follows it, for every
   `allowed` and every postcondition over `Resolved`, so a SELFDESTRUCT can be
   spoken of too. `simp only [f, tx_wp]` turns a claim about `f` into one about
   words and states. Actions that ask have their rule in `Run.wp` itself, loops
   in `Run.wp_forIn`. Compilation does not use this. -/
import Tarn.Proof.CheckedNat
import Tarn.Tx.RuleSets
import Tarn.Tx.Cases
import Tarn.Tx.Calls

namespace Tarn.Tx
open Surface

variable {α β : Type} {allowed : Allowed} {post : Resolved → Prop} {cd : TxCall} {s : Own}

namespace Run

/-! Control. -/

@[tx_wp] theorem wp_return {out : List Nat} :
    wp allowed ((pure out : Tx (List Nat)) cd s) post ↔ post (.returns out s) := Iff.rfl

@[tx_wp] theorem wp_throw {e : List Nat} :
    wp allowed ((throw e : Tx (List Nat)) cd s) post ↔ post (.reverts e) := Iff.rfl

@[tx_wp] theorem wp_pure {a : α} {k : α → Tx (List Nat)} :
    wp allowed ((pure a >>= k) cd s) post ↔ wp allowed (k a cd s) post := Iff.rfl

@[tx_wp] theorem wp_throw_bind {e : List Nat} {k : α → Tx (List Nat)} :
    wp allowed (((throw e : Tx α) >>= k) cd s) post ↔ post (.reverts e) := Iff.rfl

@[tx_wp] theorem wp_bind {x : Tx α} {f : α → Tx β} {k : β → Tx (List Nat)} :
    wp allowed (((x >>= f) >>= k) cd s) post ↔ wp allowed ((x >>= fun a => f a >>= k) cd s) post := by
  rw [Tx.bind_assoc]

@[tx_wp] theorem wp_ite {p : Prop} [Decidable p] {x y : Tx (List Nat)} :
    wp allowed ((if p then x else y) cd s) post ↔
      (p → wp allowed (x cd s) post) ∧ (¬ p → wp allowed (y cd s) post) :=
  Checked.ite_iff fun x : Tx _ => wp allowed (x cd s) post

@[tx_wp] theorem wp_ite_bind {p : Prop} [Decidable p] {x y : Tx α} {k : α → Tx (List Nat)} :
    wp allowed (((if p then x else y) >>= k) cd s) post ↔
      (p → wp allowed ((x >>= k) cd s) post) ∧ (¬ p → wp allowed ((y >>= k) cd s) post) :=
  Checked.ite_iff fun x : Tx _ => wp allowed ((x >>= k) cd s) post

theorem wp_dite_bind {p : Prop} [Decidable p] {x : p → Tx α} {y : Tx α} {k : α → Tx (List Nat)} :
    wp allowed (((if h : p then x h else y) >>= k) cd s) post ↔
      (∀ h : p, wp allowed ((x h >>= k) cd s) post) ∧ (¬ p → wp allowed ((y >>= k) cd s) post) :=
  Checked.dite_iff fun x : Tx _ => wp allowed ((x >>= k) cd s) post

@[tx_wp] theorem wp_req {b : Bool} {e : List Nat} {k : Unit → Tx (List Nat)} :
    wp allowed ((Core.req b e >>= k) cd s) post ↔
      (b = true → wp allowed (k () cd s) post) ∧ (b = false → post (.reverts e)) := by
  unfold Core.req
  cases b <;> simp [wp_throw_bind]

/-! Reads of the frame. -/

@[tx_wp] theorem wp_sload {q : Nat} {k : Nat → Tx (List Nat)} :
    wp allowed ((sload q >>= k) cd s) post ↔ wp allowed (k (s.slot q % W) cd s) post := Iff.rfl

@[tx_wp] theorem wp_tload {q : Nat} {k : Nat → Tx (List Nat)} :
    wp allowed ((tload q >>= k) cd s) post ↔ wp allowed (k (s.temp q % W) cd s) post := Iff.rfl

@[tx_wp] theorem wp_readSlot {q : Nat} {k : U256 → Tx (List Nat)} :
    wp allowed ((readSlot q >>= k) cd s) post ↔
      wp allowed (k ⟨s.slot q % W,Nat.mod_lt _ (by decide)⟩ cd s) post := Iff.rfl

@[tx_wp] theorem wp_mappingSlot {keys : List Nat} {base : Nat} {k : Nat → Tx (List Nat)} :
    wp allowed ((mappingSlot keys base >>= k) cd s) post ↔
      wp allowed (k (keys.foldl (fun acc key => hashPair cd key acc) base) cd s) post := Iff.rfl

@[tx_wp] theorem wp_caller {k : Nat → Tx (List Nat)} :
    wp allowed ((caller >>= k) cd s) post ↔ wp allowed (k cd.sender cd s) post := Iff.rfl

@[tx_wp] theorem wp_address {k : Nat → Tx (List Nat)} :
    wp allowed ((address >>= k) cd s) post ↔ wp allowed (k (cd.self % 2^160) cd s) post := Iff.rfl

@[tx_wp] theorem wp_received {k : U256 → Tx (List Nat)} :
    wp allowed ((received >>= k) cd s) post ↔
      wp allowed (k ⟨callValue cd.toCall,Nat.mod_lt _ (by decide)⟩ cd s) post := Iff.rfl

/-! A view that is lifted is read step by step. -/

attribute [tx_wp] View.lift_eq View.bind_eq View.pure_eq View.map_eq View.slot_eq View.caller_eq View.arg_eq

/-- A read whose result is known, such as an immutable word of a deployed
    account. -/
theorem wp_known {x : Tx α} {a : α} (h : ∀ s, x cd s = .pure a s) {k : α → Tx (List Nat)} :
    wp allowed ((x >>= k) cd s) post ↔ wp allowed (k a cd s) post := by
  rw [Tx.bind_apply,h]; rfl

/-! Writes. A static frame halts at the first one. -/

private theorem wp_write {f : Own → Own} {k : Unit → Tx (List Nat)} :
    wp allowed ((write f >>= k) cd s) post ↔
      (cd.static = true → post .halts) ∧ (cd.static = false → wp allowed (k () cd (f s)) post) := by
  rw [Tx.bind_apply]
  unfold write
  cases cd.static <;> simp [bind,wp]

@[tx_wp] theorem wp_sstore {q v : Nat} {k : Unit → Tx (List Nat)} :
    wp allowed ((sstore q v >>= k) cd s) post ↔
      (cd.static = true → post .halts) ∧ (cd.static = false → wp allowed (k () cd (s.sstore q v)) post) :=
  wp_write

@[tx_wp] theorem wp_tstore {q v : Nat} {k : Unit → Tx (List Nat)} :
    wp allowed ((tstore q v >>= k) cd s) post ↔
      (cd.static = true → post .halts) ∧ (cd.static = false → wp allowed (k () cd (s.tstore q v)) post) :=
  wp_write

@[tx_wp] theorem wp_emit {l : Log} {k : Unit → Tx (List Nat)} :
    wp allowed ((emit l >>= k) cd s) post ↔
      (cd.static = true → post .halts) ∧ (cd.static = false → wp allowed (k () cd (s.emit l)) post) :=
  wp_write

/-- SELFDESTRUCT ends the run in the state before the transfer. -/
@[tx_wp] theorem wp_destroy {a : Nat} :
    wp allowed ((destroy a : Tx (List Nat)) cd s) post ↔
      (cd.static = true → post .halts) ∧ (cd.static = false → post (.destroys (a % 2^160) s)) := by
  unfold destroy
  cases cd.static <;> simp [wp]

@[tx_wp] theorem wp_destroy_bind {a : Nat} {k : α → Tx (List Nat)} :
    wp allowed (((destroy a : Tx α) >>= k) cd s) post ↔
      (cd.static = true → post .halts) ∧ (cd.static = false → post (.destroys (a % 2^160) s)) := by
  rw [Link.destroy_eq,wp_destroy]

attribute [tx_wp] logWords logWord wordsBytes List.append_nil

/-! Checked arithmetic. The word that goes on has the exact value. -/

@[tx_wp] theorem wp_checkedAdd {a b : U256} {k : U256 → Tx (List Nat)} :
    wp allowed (((Checked.add a b : Tx U256) >>= k) cd s) post ↔
      (∀ h : a.val + b.val < W, wp allowed (k ⟨a.val + b.val,h⟩ cd s) post) ∧
      (W ≤ a.val + b.val → post (.reverts (panicPayload 0x11))) := by
  rw [Checked.add_eq,wp_dite_bind,Nat.not_lt]; rfl

@[tx_wp] theorem wp_checkedSub {a b : U256} {k : U256 → Tx (List Nat)} :
    wp allowed (((Checked.sub a b : Tx U256) >>= k) cd s) post ↔
      (b.val ≤ a.val → wp allowed (k ⟨a.val - b.val,Checked.sub_lt a b⟩ cd s) post) ∧
      (a.val < b.val → post (.reverts (panicPayload 0x11))) := by
  rw [Checked.sub_eq,wp_ite_bind,Nat.not_le]; rfl

@[tx_wp] theorem wp_checkedMul {a b : U256} {k : U256 → Tx (List Nat)} :
    wp allowed (((Checked.mul a b : Tx U256) >>= k) cd s) post ↔
      (∀ h : a.val * b.val < W, wp allowed (k ⟨a.val * b.val,h⟩ cd s) post) ∧
      (W ≤ a.val * b.val → post (.reverts (panicPayload 0x11))) := by
  rw [Checked.mul_eq,wp_dite_bind,Nat.not_lt]; rfl

@[tx_wp] theorem wp_checkedDiv {a b : U256} {k : U256 → Tx (List Nat)} :
    wp allowed (((Checked.div a b : Tx U256) >>= k) cd s) post ↔
      (b.val ≠ 0 → wp allowed (k ⟨a.val / b.val,Checked.div_lt a b⟩ cd s) post) ∧
      (b.val = 0 → post (.reverts (panicPayload 0x12))) := by
  rw [Checked.div_eq,wp_ite_bind,and_comm]; rfl

@[tx_wp] theorem wp_checkedMod {a b : U256} {k : U256 → Tx (List Nat)} :
    wp allowed (((Checked.mod a b : Tx U256) >>= k) cd s) post ↔
      (b.val ≠ 0 → wp allowed (k ⟨a.val % b.val,Checked.mod_lt a b⟩ cd s) post) ∧
      (b.val = 0 → post (.reverts (panicPayload 0x12))) := by
  rw [Checked.mod_eq,wp_ite_bind,and_comm]; rfl

@[tx_wp] theorem add_checked {a b : U256} : (a + b : Tx U256) = Checked.add a b := rfl
@[tx_wp] theorem sub_checked {a b : U256} : (a - b : Tx U256) = Checked.sub a b := rfl

-- `*`, `/` and `%` reach `Tx` through the arithmetic of ordinary functions.
@[tx_wp] theorem mul_checked {a b : U256} : (liftM (a * b : May U256) : Tx U256) = Checked.mul a b := by
  rw [show (a * b : May U256) = _ from Checked.mul_eq a b,Checked.mul_eq]; split <;> rfl
@[tx_wp] theorem div_checked {a b : U256} : (liftM (a / b : May U256) : Tx U256) = Checked.div a b := by
  rw [show (a / b : May U256) = _ from Checked.div_eq a b,Checked.div_eq]; split <;> rfl
@[tx_wp] theorem mod_checked {a b : U256} : (liftM (a % b : May U256) : Tx U256) = Checked.mod a b := by
  rw [show (a % b : May U256) = _ from Checked.mod_eq a b,Checked.mod_eq]; split <;> rfl

end Run

attribute [tx_wp] decide_true decide_false ne_eq not_true_eq_false not_false_eq_true true_and and_true false_and
  and_false implies_true false_implies forall_const decide_eq_true_eq decide_eq_false_iff_not Bool.not_eq_true' Bool.not_eq_false' Bool.and_eq_true
  Bool.or_eq_true List.foldl_cons List.foldl_nil imp_false Nat.not_lt Nat.not_le
attribute [tx_wp_proc] reduceCtorEq reduceIte

/-! ### Claims about a call that returned

A theorem of the form `f cd s = .pure a t → P a t` follows from `Run.wp` of
`f` with a postcondition that allows every other end. -/

namespace Resolved

/-- `P` holds of the words that a call returns and of the state it leaves. -/
def Words (P : List Nat → Own → Prop) : Resolved → Prop
  | .returns out s => P out s
  | _ => True

/-- The same for an action that returns one word. -/
def Word (P : U256 → Own → Prop) : Resolved → Prop
  | .returns [n] s => ∀ h : n < W, P ⟨n,h⟩ s
  | _ => True

variable {P : List Nat → Own → Prop} {Q : U256 → Own → Prop} {out e : List Nat} {n : Nat}

@[tx_wp] theorem words_returns : Words P (.returns out s) ↔ P out s := Iff.rfl
@[tx_wp] theorem words_reverts : Words P (.reverts e) ↔ True := Iff.rfl
@[tx_wp] theorem words_halts : Words P .halts ↔ True := Iff.rfl
@[tx_wp] theorem word_returns : Word Q (.returns [n] s) ↔ ∀ h : n < W, Q ⟨n,h⟩ s := Iff.rfl
@[tx_wp] theorem word_reverts : Word Q (.reverts e) ↔ True := Iff.rfl
@[tx_wp] theorem word_halts : Word Q .halts ↔ True := Iff.rfl

end Resolved

@[elab_as_elim] theorem returnedWords {P : List Nat → Own → Prop} {x : Tx (List Nat)}
    (out : List Nat) (t : Own) (h : x cd s = .pure out t)
    (w : Run.wp (fun _ _ _ => True) (x cd s) (Resolved.Words P)) : P out t := by
  rw [h] at w
  exact w

@[elab_as_elim] theorem returnedWord {P : U256 → Own → Prop} {x : Tx U256}
    (out : U256) (t : Own) (h : x cd s = .pure out t)
    (w : Run.wp (fun _ _ _ => True) ((x >>= fun a => pure [a.val]) cd s) (Resolved.Word P)) : P out t := by
  rw [Tx.bind_apply,h] at w
  exact w out.bound

/-! ### Exactly when a call returns

An action that asks nothing has one end, so its postcondition says which. -/

/-- The action asks nothing. `tx_silent [f, g]` unfolds the names a source gave
    its parts and goes through the steps. -/
class Tx.Silent (x : Tx α) : Prop where
  asks : x.Asks fun _ => False

namespace Tx.Silent
variable {x : Tx α}
private theorem none (h : ∀ cd s q t k, x cd s ≠ .ask q t k) : x.Silent := ⟨Asks.none h⟩
theorem bind {k : α → Tx β} (h : x.Silent) (g : ∀ a, (k a).Silent) : (x >>= k).Silent :=
  ⟨.bind h.asks fun a => (g a).asks⟩
instance {a : α} : (pure a : Tx α).Silent := ⟨.pure a⟩
instance {e : List Nat} : (throw e : Tx α).Silent := ⟨.fail e⟩
instance {p : Prop} [Decidable p] {y : Tx α} [h : x.Silent] [g : y.Silent] : (if p then x else y).Silent :=
  ⟨.branch h.asks g.asks⟩
instance {p : Prop} [Decidable p] {x : p → Tx α} {y : Tx α} [h : ∀ i, (x i).Silent] [g : y.Silent] :
    (if i : p then x i else y).Silent := by split; exact h _; exact g
instance {b : Bool} {e : List Nat} : (Core.req b e : Tx Unit).Silent := by
  unfold Core.req; cases b; exact ⟨.fail e⟩; exact ⟨.pure ()⟩
instance {v : View α} : v.toTx.Silent := ⟨.view v⟩
instance {v : View α} : (liftM v : Tx α).Silent := ⟨.view v⟩
instance {q : Nat} : (sload q).Silent := none (by intros; exact nofun)
instance {q : Nat} : (tload q).Silent := none (by intros; exact nofun)
instance {q : Nat} : (readSlot q).Silent := none (by intros; exact nofun)
instance {ks : List Nat} {b : Nat} : (mappingSlot ks b).Silent := none (by intros; exact nofun)
instance : caller.Silent := none (by intros; exact nofun)
instance : address.Silent := none (by intros; exact nofun)
instance : received.Silent := none (by intros; exact nofun)
instance {q v : Nat} : (sstore q v).Silent := ⟨.write _⟩
instance {q v : Nat} : (tstore q v).Silent := ⟨.write _⟩
instance {l : Log} : (emit l).Silent := ⟨.write _⟩
instance {ts ds : List Nat} : (logWords ts ds).Silent := ⟨.write _⟩
instance {ts : List Nat} {d : U256} : (logWord ts d).Silent := ⟨.write _⟩
instance {a b : U256} : (a + b : Tx U256).Silent := ⟨.add a b⟩
instance {a b : U256} : (a - b : Tx U256).Silent := ⟨.sub a b⟩
instance {x : May α} : (liftM x : Tx α).Silent := ⟨.view _⟩
end Tx.Silent

-- One step at a time: the instance of a long source passes Lean's size limit.
macro "tx_silent " "[" fs:ident,* "]" : tactic => do
  let fs := fs.getElems
  `(tactic| (unfold $fs*; repeat' first | intro _ | infer_instance | refine Tx.Silent.bind ?_ ?_))

@[tx_wp] theorem returns_same {o out : List Nat} {t : Own} :
    Resolved.returns o s = .returns out t ↔ out = o ∧ t = s := by
  rw [Resolved.returns.injEq,eq_comm,@eq_comm _ s]

-- The two halves of a rule meet where one end is ruled out.
@[tx_wp] theorem met_left {p q : Prop} : (p → q) ∧ p ↔ p ∧ q :=
  ⟨fun h => ⟨h.2,h.1 h.2⟩,fun h => ⟨fun _ => h.2,h.1⟩⟩
@[tx_wp] theorem met_right {p q : Prop} : p ∧ (p → q) ↔ p ∧ q :=
  ⟨fun h => ⟨h.1,h.2 h.1⟩,fun h => ⟨h.1,fun _ => h.2⟩⟩
attribute [tx_wp] Bool.not_eq_true and_self and_self_left

theorem returns_iff {x : Tx (List Nat)} (silent : x.Silent) {out : List Nat} {t : Own} :
    x cd s = .pure out t ↔ Run.wp (fun _ _ _ => True) (x cd s) (· = .returns out t) := by
  have quiet := silent.asks cd s
  cases h : x cd s with
  | ask => rw [h] at quiet; exact quiet.1.elim
  | pure => simp only [Run.wp,RunWith.pure.injEq,Resolved.returns.injEq]
  | _ => simp only [Run.wp,reduceCtorEq]

end Tarn.Tx
