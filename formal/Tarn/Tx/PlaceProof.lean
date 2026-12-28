/- What reads a place, as actions that the reader has a rule for. `Place` says
   it with the decoders of the shared ABI, and these equations are how
   `tx_dispatch` opens them. Nothing here is in a statement. -/
import Tarn.Tx.Place
import Tarn.Tx.Link

namespace Tarn.Tx.Place

private theorem bit_and (p q : Prop) [Decidable p] [Decidable q] :
    wand (if p then 1 else 0) (if q then 1 else 0) = if p ∧ q then 1 else 0 := by
  by_cases p <;> by_cases q <;> simp [*,wand]

private theorem bit_not (p : Prop) [Decidable p] :
    wiszero (if p then 1 else 0) = if ¬p then 1 else 0 := by
  by_cases p <;> simp [*,wiszero]

/-- Zero where the offset `rel` in word `slot` of the head at `base` is one. -/
def astray (n rel base slot words : Nat) : Nat :=
  wor (wlt n base) (wor (wiszero (wlt slot words)) (wor (wmod rel 32) (wor (wlt (wdiv rel 32) words) (wlt (wsub n base) rel))))

/-- Zero where the array of `len` behind it fits too. `most` is the length
    that the room allows. -/
def short (n at_ most len : Nat) : Nat := wor (wlt (wsub n at_) 32) (wlt most len)

private theorem wor_zero (x y : Nat) : wor x y = 0 ↔ x = 0 ∧ y = 0 := Nat.or_eq_zero_iff

private theorem lt_zero (a b : Nat) : wlt a b = 0 ↔ ¬ a < b := by unfold wlt; split <;> simp [*]

private theorem not_lt_zero (a b : Nat) : wiszero (wlt a b) = 0 ↔ a < b := by
  unfold wiszero wlt; by_cases h : a < b <;> simp [h]

theorem pointer_with {α : Type} (cd : Call) (base slot words : Nat) (k : Nat → May α) :
    Prelude.withAbiPointer cd base slot words k =
      (let rel := cd (wadd base (wmul 32 slot))
       if astray (dataSize cd) rel base slot words = 0 then k (wadd base rel) else .error []) := by
  have turn : wmul slot 32 = wmul 32 slot := by unfold wmul; rw [Nat.mul_comm]
  have iz (x : Nat) : wiszero x = if x = 0 then 1 else 0 := rfl
  simp only [Prelude.withAbiPointer,turn,astray,wor_zero,lt_zero,not_lt_zero]
  generalize cd (wadd base (wmul 32 slot)) = rel
  simp only [wlt,bit_not,iz (wmod rel 32),bit_and]
  by_cases a : dataSize cd < base <;> by_cases b : slot < words <;> by_cases c : wmod rel 32 = 0 <;>
    by_cases d : wdiv rel 32 < words <;> by_cases e : wsub (dataSize cd) base < rel <;>
    simp [a,b,c,d,e,choose]

theorem tail_with (cd : Call) (base slot words : Nat) (cap : Nat → Nat) :
    Prelude.abiTailAt cd base slot cap words =
      (let rel := cd (wadd base (wmul 32 slot))
       let at_ := wadd base rel
       let len := cd at_
       if wor (astray (dataSize cd) rel base slot words)
         (short (dataSize cd) at_ (cap (wdiv (wsub (dataSize cd) (wadd at_ 32)) 32)) len) = 0
       then .ok (wadd at_ 32,len) else .error []) := by
  simp only [Prelude.abiTailAt,pointer_with,wor_zero,short,lt_zero]
  generalize cd (wadd base (wmul 32 slot)) = rel
  by_cases a : astray (dataSize cd) rel base slot words = 0 <;> simp only [a,ite_true,ite_false,true_and,false_and]
  have small : wmul (cd (wadd base rel)) 1 = cd (wadd base rel) := by
    unfold wmul; rw [Nat.mul_one]; exact Nat.mod_eq_of_lt (cd.word_lt _)
  simp only [wlt,bit_not,bit_and]
  by_cases f : wsub (dataSize cd) (wadd base rel) < 32 <;>
    by_cases g : cap (wdiv (wsub (dataSize cd) (wadd (wadd base rel) 32)) 32) < cd (wadd base rel) <;>
    simp [f,g,small]

private theorem req {α : Type} (p : Prop) [Decidable p] (k : Tx α) (cd : TxCall) (s : Own) :
    (Core.req (decide p) [] >>= fun _ => k) cd s = if p then k cd s else .reverts [] := by
  unfold Core.req
  by_cases h : p <;> simp [h] <;> rfl

private theorem getSize {α : Type} (k : Nat → Tx α) (cd : TxCall) (s : Own) :
    (Core.callSize >>= k) cd s = k (dataSize cd.toCall) cd s := by
  unfold Core.callSize; rfl

private theorem getWord {α : Type} (a : Nat) (k : Nat → Tx α) (cd : TxCall) (s : Own) :
    (Core.callWord a >>= k) cd s = k (cd.toCall a) cd s := by
  unfold Core.callWord; rfl

theorem pointer_eq (base slot words : Nat) : (pointer base slot words).toTx =
    (Core.callSize >>= fun n => Core.callWord (wadd base (wmul 32 slot)) >>= fun rel =>
      Core.req (decide (astray n rel base slot words = 0)) [] >>= fun _ => pure (wadd base rel)) := by
  funext cd s
  rw [getSize,getWord,req]
  unfold View.toTx pointer Prelude.abiPointer
  simp only [pointer_with]
  by_cases h : astray (dataSize cd.toCall) (cd.toCall (wadd base (wmul 32 slot))) base slot words = 0 <;>
    simp only [h,ite_true,ite_false] <;> rfl

private theorem tail_eq (base slot words : Nat) (cap : Nat → Nat) :
    (View.toTx fun cd _ => Prelude.abiTailAt cd.toCall base slot cap words) =
    (Core.callSize >>= fun n => Core.callWord (wadd base (wmul 32 slot)) >>= fun rel =>
      Core.callWord (wadd base rel) >>= fun len =>
      Core.req (decide (wor (astray n rel base slot words)
        (short n (wadd base rel) (cap (wdiv (wsub n (wadd (wadd base rel) 32)) 32)) len) = 0)) [] >>= fun _ =>
      pure (wadd (wadd base rel) 32,len)) := by
  funext cd s
  rw [getSize,getWord,getWord,req]
  unfold View.toTx
  simp only [tail_with]
  generalize wor _ _ = bad
  by_cases h : bad = 0 <;> simp only [h,ite_true,ite_false] <;> rfl

theorem elements_eq (each base slot words : Nat) : (elements each base slot words).toTx =
    (Core.callSize >>= fun n => Core.callWord (wadd base (wmul 32 slot)) >>= fun rel =>
      Core.callWord (wadd base rel) >>= fun len =>
      Core.req (decide (wor (astray n rel base slot words)
        (short n (wadd base rel) (wdiv (wdiv (wsub n (wadd (wadd base rel) 32)) 32) each) len) = 0)) [] >>= fun _ =>
      pure (wadd (wadd base rel) 32,len)) := tail_eq ..

theorem blob_eq (base slot words : Nat) : (blob base slot words).toTx =
    (Core.callSize >>= fun n => Core.callWord (wadd base (wmul 32 slot)) >>= fun rel =>
      Core.callWord (wadd base rel) >>= fun len =>
      Core.req (decide (wor (astray n rel base slot words)
        (short n (wadd base rel) (wmul (wdiv (wsub n (wadd (wadd base rel) 32)) 32) 32) len) = 0)) [] >>= fun _ =>
      pure (wadd (wadd base rel) 32,len)) := tail_eq ..

end Tarn.Tx.Place
