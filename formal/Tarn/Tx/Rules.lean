/- Weakest preconditions of the ordinary actions, for claims about a source.
   Each rule rewrites `Run.wp` of an action and what follows it, for every
   `allowed` and every postcondition over `Resolved`, so a SELFDESTRUCT can be
   spoken of too. `simp only [f, tx_wp]` turns a claim about `f` into one about
   words and states. After a question it covers every answer that `allowed`
   leaves. A loop needs an invariant: `Run.wp_forIn` in `Inverse`. Compilation
   does not use this. -/
import Tarn.Proof.CheckedNat
import Tarn.Tx.RuleSets
import Tarn.Tx.Cases
import Tarn.Tx.Calls
import Tarn.Tx.Recover
import Tarn.Tx.Immutable
import Tarn.Tx.Link
import Tarn.Tx.Schema
import Tarn.Tx.FieldProof

namespace Tarn.Tx
open Surface

variable {α β : Type} {allowed : Allowed} {post : Resolved → Prop} {cd : TxCall} {s : Own}

open Lean Meta in
/-- Opens what `Field` says of an access to a declared field, so that a getter
    or a setter that a proof opens is seen as reads and writes of slots. A
    declared field is only opened under a name that takes a part of it. -/
dsimproc_decl tx_field (_) := fun e => withDefault do
  let some c := e.getAppFn.constName? | return .continue
  if let some info ← getProjectionFnInfo? c then
    unless [``Field,``Cell,``Codec].contains c.getPrefix && e.getAppNumArgs > info.numParams do return .continue
    let whole ← whnf (e.getArg! info.numParams)
    unless whole.isAppOf info.ctorName do return .continue
    return .visit (mkAppN (whole.getArg! (info.numParams + info.i)) (e.getAppArgs.extract (info.numParams + 1) e.getAppNumArgs)).headBeta
  -- A codec is only opened under what it is asked for, and the rest with its
  -- cell, so that `simp` never goes through a cell and its proof.
  unless [``Field,``Cell].contains c.getPrefix && (c == ``Field.value || fieldNames.contains c) do return .continue
  unless e.getAppNumArgs > 1 do return .continue
  let some e ← unfoldDefinition? e | return .continue
  return .visit e.headBeta

attribute [tx_wp_proc] tx_field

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

/-- A view that only reads: the block and the transaction, or an immutable
    word. `tx_wp` unfolds these names to this form. -/
@[tx_wp] theorem wp_read {f : TxCall → Own → α} {k : α → Tx (List Nat)} :
    wp allowed ((View.toTx (fun cd s => .ok (f cd s)) >>= k) cd s) post ↔ wp allowed (k (f cd s) cd s) post := Iff.rfl

attribute [tx_wp] Tx.origin Tx.gasprice Tx.blockhash Tx.coinbase Tx.timestamp Tx.number Tx.prevrandao
  Tx.gaslimit Tx.chainid Tx.selfbalance Tx.basefee Tx.blobbasefee Tx.blobhash View.origin.eq_unfold
  View.gasprice.eq_unfold View.blockhash.eq_unfold View.coinbase.eq_unfold View.timestamp.eq_unfold
  View.number.eq_unfold View.prevrandao.eq_unfold View.gaslimit.eq_unfold View.chainid.eq_unfold
  View.selfbalance.eq_unfold View.basefee.eq_unfold View.blobbasefee.eq_unfold View.blobhash.eq_unfold

/-- What is read of the calldata, hashes of words among it. -/
@[tx_wp] theorem wp_readCall {f : Call → α} {k : α → Tx (List Nat)} :
    wp allowed ((MonadTarn.readCall f >>= k) cd s) post ↔ wp allowed (k (f cd.toCall) cd s) post := Iff.rfl

attribute [tx_wp] Core.callWord Core.callSize Core.callValue Core.hashPacked

/-- An immutable word of an account whose code is the runtime and then `ws`.
    Give `own` to `simp`, which finds the word. -/
theorem wp_immutable {code ws : List Nat} (own : cd.chain.codeAt (cd.self % 2^160) = code ++ wordsBytes ws)
    {n i : Nat} (size : ws.length = n) (h : i < ws.length) {k : U256 → Tx (List Nat)} :
    wp allowed (((View.immutable n i).toTx >>= k) cd s) post ↔
      wp allowed (k ⟨ws[i] % W,Nat.mod_lt _ (by decide)⟩ cd s) post := by
  have e : (View.immutable n i).toTx cd s = .pure ⟨ws[i] % W,Nat.mod_lt _ (by decide)⟩ s := by
    change RunWith.pure (⟨wordAt (ownData n cd) i,_⟩ : U256) s = _
    simp only [immutable_word size own h]
  rw [Tx.bind_apply,e]; rfl

/-- Where an element of a vector in storage starts, in numbers. With it `tx_wp`
    reads `S.xs.get i` and the like as an access to that slot. -/
@[tx_wp] theorem wp_vectorSlot {v : StorageVector} {i : U256} {k : Nat → Tx (List Nat)} :
    wp allowed (((v.slot i).toTx >>= k) cd s) post ↔
      (i.val < v.len → wp allowed (k (v.base + i.val*v.stride) cd s) post) ∧
      (v.len ≤ i.val → post (.reverts (panicPayload 0x32))) := by
  unfold StorageVector.slot
  split
  · rename_i h
    simp only [h,true_implies,Nat.not_le_of_lt h,false_implies,and_true]
    rw [← v.start_eq h]; rfl
  · rename_i h
    simp only [h,false_implies,Nat.le_of_not_lt h,true_implies,true_and]
    rw [← StorageVector.outside_eq]; rfl

attribute [tx_wp] StorageVector.get StorageVector.set

/-- An array or `bytes` as a method of the table takes it. -/
@[tx_wp] theorem wp_sized {x : Nat × Nat} {k : CallArray α → Tx (List Nat)} :
    wp allowed (((External.sized x).toTx >>= k) cd s) post ↔
      (x.2 < 2^64 → wp allowed (k (External.list x) cd s) post) ∧ (2^64 ≤ x.2 → post (.reverts [])) := by
  unfold External.sized
  rw [View.bind_eq,View.need_eq]
  rw [wp_bind,wp_req,decide_eq_true_eq,decide_eq_false_iff_not,Nat.not_lt]; rfl

/-- So a claim that a revert satisfies has to be shown of the array alone. -/
theorem wp_of_list {x : Nat × Nat} {k : CallArray α → Tx (List Nat)} (reverts : post (.reverts []))
    (h : wp allowed (k (External.list x) cd s) post) : wp allowed (((External.sized x).toTx >>= k) cd s) post :=
  wp_sized.mpr ⟨fun _ => h,fun _ => reverts⟩

/-- An array element. An index past the end reverts with empty data, and so
    does a word that is no address. -/
@[tx_wp] theorem wp_itemWord {xs : CallArray U256} {i : Nat} {k : U256 → Tx (List Nat)} :
    wp allowed (((xs.item i).toTx >>= k) cd s) post ↔
      (i < xs.len → wp allowed (k ⟨cd.toCall (wadd xs.off (wmul 32 i)),cd.toCall.word_lt _⟩ cd s) post) ∧
      (xs.len ≤ i → post (.reverts [])) := by
  unfold CallArray.item
  rw [View.bind_eq,View.need_eq]
  rw [wp_bind,wp_req,decide_eq_true_eq,decide_eq_false_iff_not,Nat.not_lt]; rfl

private theorem read_address (off : Nat) : (Element.read off : View Address).toTx =
    (Core.callWord off >>= fun x => Core.req (decide (x ≤ 2^160-1)) [] >>= fun _ => pure (Address.ofWord x)) := by
  show View.toTx (_ >>= _) = _
  rw [View.bind_eq,View.lift_word]
  refine congrArg (_ >>= ·) (funext fun x => ?_)
  rw [View.bind_eq,View.need_eq]; rfl

@[tx_wp] theorem wp_itemAddress {xs : CallArray Address} {i : Nat} {k : Address → Tx (List Nat)} :
    wp allowed (((xs.item i).toTx >>= k) cd s) post ↔
      (i < xs.len →
        (cd.toCall (wadd xs.off (wmul 32 i)) ≤ 2^160-1 →
          wp allowed (k (Address.ofWord (cd.toCall (wadd xs.off (wmul 32 i)))) cd s) post) ∧
        (2^160-1 < cd.toCall (wadd xs.off (wmul 32 i)) → post (.reverts []))) ∧
      (xs.len ≤ i → post (.reverts [])) := by
  unfold CallArray.item
  rw [View.bind_eq,View.need_eq]
  rw [wp_bind,wp_req,decide_eq_true_eq,decide_eq_false_iff_not,Nat.not_lt,read_address]
  change (_ → wp allowed (((Core.callWord _ >>= fun x => Core.req (decide (x ≤ 2^160-1)) [] >>= fun _ =>
    (pure (Address.ofWord x) : Tx Address)) >>= k) cd s) post) ∧ _ ↔ _
  rw [wp_bind,Core.callWord,wp_readCall,wp_bind,wp_req,decide_eq_true_eq,decide_eq_false_iff_not,Nat.not_le]; rfl

/-- The input with `bytes` at its end. -/
@[tx_wp] theorem wp_forward {sel : Nat} {args : List Nat} {b : CallBytes} {k : List Nat → Tx (List Nat)} :
    wp allowed ((Tx.forward sel args b >>= k) cd s) post ↔
      (b.len < 2^64 → wp allowed (k (callData sel (args ++ [32 * (args.length + 1), b.len]) ++
        bytesAt cd.data b.off b.len ++ Tx.padding b.len) cd s) post) ∧
      (2^64 ≤ b.len → post (.reverts [])) := by
  unfold Tx.forward
  rw [wp_bind,wp_req,decide_eq_true_eq,decide_eq_false_iff_not,Nat.not_lt]; rfl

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

/-! Questions. What follows is owed for each allowed answer. -/

/-- A call that sends value halts in a static frame. -/
@[tx_wp] theorem wp_call {a v g : Nat} {i : List Nat} {k : Bool × List Nat → Tx (List Nat)} :
    wp allowed ((call a v g i >>= k) cd s) post ↔
      (cd.static = true ∧ 0 < v → post .halts) ∧
      (¬ (cd.static = true ∧ 0 < v) →
        (∀ d, allowed (.call (a % 2^160) v g i) s (.failed d) → wp allowed (k (false,d) cd s) post) ∧
        ∀ d st added, allowed (.call (a % 2^160) v g i) s (.ok d st added) →
          wp allowed (k (true,d) cd (s.afterCall st added)) post) := by
  rw [Tx.bind_apply]
  unfold call
  rw [← decide_eq_true_eq (p := 0 < v),← Bool.and_eq_true]
  split
  · rename_i h; exact ⟨fun w => ⟨fun _ => w,fun n => absurd h n⟩,fun w => w.1 h⟩
  · rename_i h
    refine ⟨fun w => ⟨fun p => absurd p h,fun _ => ⟨fun d => w (.failed d),fun d st l => w (.ok d st l)⟩⟩,
      fun w a => ?_⟩
    cases a
    · exact (w.2 h).1 _
    · exact (w.2 h).2 _ _ _

@[tx_wp] theorem wp_static {a g : Nat} {i : List Nat} {k : Bool × List Nat → Tx (List Nat)} :
    wp allowed ((static a g i >>= k) cd s) post ↔
      ∀ r, allowed (.static (a % 2^160) g i) s r → wp allowed (k r cd s) post := Iff.rfl

@[tx_wp] theorem wp_create {v : Nat} {salt : Option Nat} {i : List Nat} {k : Nat × List Nat → Tx (List Nat)} :
    wp allowed ((Tx.create v salt i >>= k) cd s) post ↔
      (cd.static = true ∨ 49152 < i.length → post .halts) ∧
      (¬ (cd.static = true ∨ 49152 < i.length) →
        (∀ d, allowed (.create v salt i) s (.failed d) → wp allowed (k (0,d) cd s) post) ∧
        ∀ a st added, allowed (.create v salt i) s (.ok a st added) →
          wp allowed (k (a % 2^160,[]) cd (s.afterCall st added)) post) := by
  rw [Tx.bind_apply]
  unfold Tx.create
  have e : (cd.static || decide (49152 < i.length)) = true ↔ cd.static = true ∨ 49152 < i.length := by
    rw [Bool.or_eq_true,decide_eq_true_eq]
  split
  · rename_i h; exact ⟨fun w => ⟨fun _ => w,fun n => absurd (e.mp h) n⟩,fun w => w.1 (e.mp h)⟩
  · rename_i h
    replace h := mt e.mpr h
    refine ⟨fun w => ⟨fun p => absurd p h,fun _ => ⟨fun d => w (.failed d),fun a st l => w (.ok a st l)⟩⟩,
      fun w a => ?_⟩
    cases a
    · exact (w.2 h).1 _
    · exact (w.2 h).2 _ _ _

/-- ecrecover is a closed call: its answer is the chain's, not `allowed`'s. -/
@[tx_wp] theorem wp_recover {h v r t : Nat} {k : Nat → Tx (List Nat)} :
    wp allowed ((Tx.recover h v r t >>= k) cd s) post ↔
      (∀ w, precompileWord cd.toCall .ecRecover ([h,v,r,t].flatMap wordBytes) = some w →
        wp allowed (k w cd s) post) ∧
      (precompileWord cd.toCall .ecRecover ([h,v,r,t].flatMap wordBytes) = none → post (.reverts [])) := by
  rw [Tx.bind_apply]
  unfold Tx.recover
  split <;> rename_i e <;> rw [e]
  · exact ⟨fun w => ⟨nofun,fun _ => w⟩,fun w => w.2 rfl⟩
  · exact ⟨fun w => ⟨fun _ e => Option.some.inj e ▸ w,nofun⟩,fun w => w.1 _ rfl⟩

/-! What the assumptions of `Answers` say of one answer. -/

@[tx_wp] theorem _root_.Tarn.Tx.locked_iff {lock : Nat} {q : Question} {a : q.Answer} :
    Locked lock q s a ↔ (s.temp lock % W = 1 → match q.brings a with
      | some (st,added) => Own.Same s (s.afterCall st added) ∧ added = []
      | none => True) := by
  unfold Locked
  cases q.brings a with
  | none => exact ⟨fun _ _ => trivial,fun _ _ _ _ => nofun⟩
  | some x => exact ⟨fun h l => h l _ _ rfl,fun h l _ _ e => by cases e; exact h l⟩

/-- `Own.Same` as equations that `simp` can rewrite with. -/
theorem _root_.Tarn.Tx.Own.same_iff {t : Own} : Own.Same s t ↔
    (∀ k, k < W → t.slot k % W = s.slot k % W) ∧ ∀ k, k < W → t.temp k % W = s.temp k % W :=
  ⟨fun h => ⟨h.slot,h.temp⟩,fun h => ⟨h.1,h.2⟩⟩

attribute [tx_wp] Preserves Own.after Question.brings Leaves

/-! What a source does with a reply. -/

@[tx_wp] theorem wp_bubble {d : List Nat} :
    wp allowed ((bubble d : Tx (List Nat)) cd s) post ↔ post (.reverts (replyBytes d)) := Iff.rfl

@[tx_wp] theorem wp_bubble_bind {d : List Nat} {k : α → Tx (List Nat)} :
    wp allowed (((bubble d : Tx α) >>= k) cd s) post ↔ post (.reverts (replyBytes d)) := Iff.rfl

@[tx_wp] theorem wp_replySize {d : List Nat} {k : Nat → Tx (List Nat)} :
    wp allowed ((replySize d >>= k) cd s) post ↔ wp allowed (k (d.length % W) cd s) post := Iff.rfl

attribute [tx_wp] succeed installed tryCall tryCreate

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

/-- A signed operator or cast, whatever it is: what it gives and what it
    reverts with. Nothing here says it as a number. -/
@[tx_wp] theorem wp_signed {n : Nat} {x : May (IntN n)} {k : IntN n → Tx (List Nat)} :
    wp allowed (((liftM x : Tx (IntN n)) >>= k) cd s) post ↔
      (∀ c, x = .ok c → wp allowed (k c cd s) post) ∧ (∀ e, x = .error e → post (.reverts e)) := by
  cases x with
  | ok c => exact ⟨fun h => ⟨fun _ e => by cases e; exact h,fun _ e => (nomatch e)⟩,fun h => h.1 c rfl⟩
  | error e => exact ⟨fun h => ⟨fun _ e => (nomatch e),fun _ e => by cases e; exact h⟩,fun h => h.2 e rfl⟩

attribute [tx_wp] Link.may_viewed Link.may_asked Link.may_bind Link.may_pure Link.may_throw Link.may_split
  Link.add_checked Link.sub_checked Link.mul_checked Link.div_checked Link.mod_checked

end Run

attribute [tx_wp] decide_true decide_false ne_eq not_true_eq_false not_false_eq_true true_and and_true
  false_and and_false true_or or_true false_or or_false implies_true false_implies forall_const
  decide_eq_true_eq decide_eq_false_iff_not Bool.not_eq_true' Bool.not_eq_false' Bool.and_eq_true
  Bool.or_eq_true List.foldl_cons List.foldl_nil List.length_cons List.length_nil List.getElem_cons_zero
  List.getElem_cons_succ imp_false Nat.not_lt Nat.not_le
attribute [tx_wp_proc] reduceCtorEq reduceIte Nat.reduceAdd Nat.reduceLT Nat.reduceEqDiff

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
/-- An action that asks nothing asks only what `P` allows. -/
theorem any {P : Question → Prop} [h : x.Silent] : x.Asks P := by
  have weaken : ∀ r : RunWith α, Asks.go (fun _ => False) r → Asks.go P r := fun r h => by
    cases r <;> first | trivial | exact h.1.elim
  exact fun cd s => weaken _ (h.asks cd s)
instance {a : α} : (pure a : Tx α).Silent := ⟨.pure a⟩
instance {e : List Nat} : (throw e : Tx α).Silent := ⟨.fail e⟩
theorem branch {p : Prop} [Decidable p] {y : Tx α} (h : x.Silent) (g : y.Silent) :
    (if p then x else y).Silent := ⟨.branch h.asks g.asks⟩
instance {p : Prop} [Decidable p] {y : Tx α} [h : x.Silent] [g : y.Silent] : (if p then x else y).Silent :=
  h.branch g
instance {p : Prop} [Decidable p] {x : p → Tx α} {y : Tx α} [h : ∀ i, (x i).Silent] [g : y.Silent] :
    (if i : p then x i else y).Silent := by split; exact h _; exact g
instance {b : Bool} {e : List Nat} : (Core.req b e : Tx Unit).Silent := by
  unfold Core.req; cases b; exact ⟨.fail e⟩; exact ⟨.pure ()⟩
instance {v : View α} : v.toTx.Silent := ⟨.view v⟩
instance {v : View α} : (liftM v : Tx α).Silent := ⟨.view v⟩
instance {r : Bool × List Nat} : (succeed r).Silent := ⟨.succeed r⟩
instance {d : List Nat} : (replySize d).Silent := none (by intros; exact nofun)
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
instance {x : May α} : (liftM x : Tx α).Silent := ⟨.view _⟩
theorem write {v : Nat} : ∀ {c : Cell}, (c.write v).Silent
  | ⟨_,_,_,true,_,_,_,_⟩ => .bind inferInstance fun _ => inferInstance
  | ⟨_,_,_,false,_,_,_,_⟩ => inferInstanceAs (sstore _ _).Silent

/-! Storing a declared field: which of them fits is found by opening the
field. -/
variable {c : Cell}
theorem uint256 {x : U256} : (Field.set ⟨c,.uint256⟩ x).Silent := write
theorem address' {x : Address} : (Field.set ⟨c,.address⟩ x).Silent := write
theorem bool {x : Bool} : (Field.set ⟨c,.bool⟩ x).Silent := write
theorem uint {x : U256} : (Field.set ⟨c,.uint⟩ x).Silent := .bind inferInstance fun _ => write
theorem bytes32 {x : Bytes32} : (Field.set ⟨c,.bytes32⟩ x).Silent := write
theorem int256 {x : I256} : (Field.set ⟨c,.int256⟩ x).Silent := write
theorem int {bits : Nat} {x : IntN bits} : (Field.set ⟨c,.int bits⟩ x).Silent := write
end Tx.Silent

-- One step at a time: the instance of a long source passes Lean's size limit.
macro "tx_silent " "[" fs:ident,* "]" : tactic => do
  let fs := fs.getElems
  `(tactic| (
    unfold $fs*
    repeat' first
      | intro _ | infer_instance | refine Tx.Silent.bind ?_ ?_ | refine Tx.Silent.branch ?_ ?_
      | exact Tx.Silent.uint256 | exact Tx.Silent.address' | exact Tx.Silent.bool | exact Tx.Silent.uint
      | exact Tx.Silent.bytes32 | exact Tx.Silent.int256 | exact Tx.Silent.int))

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
