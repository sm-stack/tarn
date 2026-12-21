/- Normalize standard do to trees. These lemmas only concern the source,
   independently of bytecode reflection. -/
import Tarn.Tx.Machine
import Tarn.Proof.Sound

namespace Tarn.Tx

variable {α β : Type}

theorem Tx.bind_apply (x : Tx α) (k : α → Tx β) (cd : TxCall) (s : Own) :
    (x >>= k) cd s = Run.bind (x cd s) (fun a => k a cd) := rfl

theorem Tx.map_apply (k : α → β) (x : Tx α) (cd : TxCall) (s : Own) :
    (k <$> x) cd s = Run.bind (x cd s) (fun a s => .pure (k a) s) := rfl

theorem Tx.pure_apply (a : α) (cd : TxCall) (s : Own) :
    (pure a : Tx α) cd s = .pure a s := rfl

theorem req_apply (b : Bool) (cd : TxCall) (s : Own) :
    (Core.req b [] : Tx Unit) cd s = if b then .pure () s else .reverts [] := by
  cases b <;> unfold Core.req <;> rfl

theorem word_apply (o : Nat) (cd : TxCall) (s : Own) :
    (Core.callWord o : Tx Nat) cd s = .pure (cd.toCall o) s := by
  unfold Core.callWord
  rfl

theorem word_debit {a b : Nat} (ha : a < W) (hb : b ≤ a) : (a + W - b) % W = a - b := by
  rw [show a + W - b = a - b + W by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

theorem sender_mask (cd : TxCall) : cd.sender % 2^160 = cd.sender := Nat.mod_mod _ _

theorem masked_debit {a b : Nat} (h : b ≤ a % W) : (a % W + W - b) % W = a % W - b :=
  word_debit (Nat.mod_lt _ (by decide)) h

theorem copied_word (data : List Nat) (dst : Nat) (mem : Nat → Nat)
    (enough : 32 ≤ data.length) :
    loadWord (copyBytes data dst 32 mem) dst = loadWord (fun i => data.getD i 0) 0 := by
  unfold loadWord
  rw [Kernel.bytesAt_congr (g := fun i => data.getD i 0) 32 dst 0]
  intro i hi
  simp [copyBytes, Nat.min_eq_left enough, hi]

-- Reduce the monadic spine first, leaving loops opaque. The range rule
-- consumes a whole loop before the ordinary effects are unfolded.
macro "tx_spine" : tactic =>
  `(tactic| (
    simp only [forIn, Core.forLoop, MonadTarn.turns, Std.Legacy.Range.size,
      Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one, Tx.bind_assoc, Tx.pure_bind,
      Tx.bind_apply, Tx.map_apply, Tx.pure_apply, caller, word_apply, Run.bind]))

theorem lt_zero (a b : Nat) : ((if a < b then 1 else 0 : Nat) = 0) = (b ≤ a) := by
  split <;> simp_all

theorem sender_lt (cd : TxCall) : cd.sender < 2^160 := Nat.mod_lt _ (by decide)

end Tarn.Tx
