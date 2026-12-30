/- What the operations of `Ownable` do, for a Spec: who gets past `only`, and
   what a transfer leaves. No statement of a contract reads this file. -/
import Tarn.Tx.Std.Ownable
import Tarn.Tx.AnswersProof
import Tarn.Tx.FieldProof

namespace Tarn.Tx.Std.Ownable
open Surface

variable {allowed : Allowed} {post : Resolved → Prop} {cd : TxCall} {s t : Own} {owner : Field Address}
  {denied zero : Address → List Nat}

/-- What `only` does, whole. -/
theorem only_apply : only owner denied cd s =
    if cd.sender = (owner.value s).val then .pure () s else .reverts (denied (Address.ofWord cd.sender)) := by
  show Core.req (m := Tx) (decide (cd.sender = (owner.value s).val)) _ cd s = _
  rw [check_apply]
  by_cases h : cd.sender = (owner.value s).val
  · rw [decide_eq_true h,ite_eq_left h]; rfl
  · rw [decide_eq_false h,ite_eq_right h]; rfl

/-- What follows `only` runs for the owner, in the same state, and anyone else
    is refused with the error. -/
theorem wp_only {k : Unit → Tx (List Nat)} :
    Run.wp allowed ((only owner denied >>= k) cd s) post ↔
      (cd.sender = (owner.value s).val → Run.wp allowed (k () cd s) post) ∧
      (cd.sender ≠ (owner.value s).val → post (.reverts (denied (Address.ofWord cd.sender)))) := by
  show Run.wp allowed (Run.bind (only owner denied cd s) fun a => k a cd) post ↔ _
  rw [only_apply]
  split
  · rename_i h; exact ⟨fun w => ⟨fun _ => w,fun n => absurd h n⟩,fun w => w.1 h⟩
  · rename_i h; exact ⟨fun w => ⟨fun p => absurd p h,fun _ => w⟩,fun w => w.2 h⟩

/-- Access control: a method that starts with `only` commits nothing and asks
    nothing for a caller who is not the owner. -/
theorem refused {k : Unit → Tx (List Nat)} (h : cd.sender ≠ (owner.value s).val) :
    (only owner denied >>= k) cd s = .reverts (denied (Address.ofWord cd.sender)) := by
  show Run.bind (only owner denied cd s) (fun a => k a cd) = _
  rw [only_apply,ite_eq_right h]; rfl

/-- What `transfer` does, whole: where it goes through, the state is the old
    one with the owner written. The hypothesis is `rfl` for a declared field. -/
theorem transfer_apply (codec : owner.codec = Codec.address) (next : Address) :
    transfer owner next denied zero cd s =
      if cd.sender = (owner.value s).val then
        if next.val = 0 then .reverts (zero next)
        else if cd.static then .halts else .pure (owner.value s) (owner.cell.written s next.val)
      else .reverts (denied (Address.ofWord cd.sender)) := by
  show Run.bind (only owner denied cd s) (fun _ => _) = _
  rw [only_apply]
  split
  · show Run.bind (Core.req (m := Tx) (decide (next.val ≠ 0)) (zero next) cd s) (fun _ s => Run.bind (owner.set next cd s) _) = _
    rw [check_apply]
    by_cases h : next.val = 0
    · rw [decide_eq_false (not_not_intro h),ite_eq_left h]; rfl
    · rw [decide_eq_true h,ite_eq_right h]
      show Run.bind (owner.set next cd s) _ = _
      rw [Field.set_address owner codec]
      split <;> rfl
  · rfl

/-- After a transfer that returned, the caller was the owner and `next` is. -/
theorem transferred (codec : owner.codec = Codec.address) (size : owner.cell.size = 20) {next old : Address}
    (h : transfer owner next denied zero cd s = .pure old t) :
    cd.sender = (owner.value s).val ∧ next.val ≠ 0 ∧ old = owner.value s ∧ owner.value t = next := by
  rw [transfer_apply codec] at h
  split at h
  · split at h
    · cases h
    · split at h
      · cases h
      · cases h
        exact ⟨‹_›,‹_›,rfl,owner.value_address codec size next s⟩
  · cases h

/-- A transfer writes one slot. -/
theorem transfer_kept (codec : owner.codec = Codec.address) {next old : Address}
    (h : transfer owner next denied zero cd s = .pure old t) :
    (∀ q, q ≠ owner.cell.slot → t.slot q = s.slot q) ∧ t.temp = s.temp ∧ t.logs = s.logs := by
  rw [transfer_apply codec] at h
  split at h
  · split at h
    · cases h
    · split at h
      · cases h
      · cases h
        exact ⟨fun q n => owner.cell.written_slot s _ n,rfl,rfl⟩
  · cases h

end Tarn.Tx.Std.Ownable
