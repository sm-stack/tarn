/- The caller stores the stack top first after the memory prefix. The
   satellite loads these slots in reverse order to restore that stack. -/
import Tarn.Tx.PackedCall

namespace Tarn.Tx.PackedCall

def save (mem : Nat → Nat) (base : Nat) : List Nat → (Nat → Nat)
  | [] => mem
  | x :: xs => save (storeWord mem base x) (base+32) xs

theorem before (base : Nat) (st : List Nat) (mem : Nat → Nat) (k : Nat) (lt : k < base) :
    save mem base st k = mem k := by
  induction st generalizing base mem with
  | nil => rfl
  | cons x xs ih =>
    rw [save,ih _ _ (by omega),Kernel.storeWord_out _ _ _ (.inl lt)]

def pack (mem : Nat → Nat) (base : Nat) (st : List Nat) (cd : TxCall) :=
  EVM.write (save mem base st) (base + 32 * st.length) cd.size (fun i => cd.data i % 256)

theorem payload {cd : TxCall} (real : cd.Padded) (mem : Nat → Nat) (base : Nat) (st : List Nat)
    (i : Nat) (lt : i < cd.size) :
    pack mem base st cd (base + 32 * st.length + i) = cd.data i := by
  unfold pack EVM.write
  rw [ite_eq_left ⟨Nat.le_add_right _ _,Nat.add_lt_add_left lt _⟩,Nat.add_sub_cancel_left]
  exact Nat.mod_eq_of_lt (real.2.1 i)

def child (cd : TxCall) (addr : Nat) (mem : Nat → Nat) (base : Nat) (st : List Nat) :=
  EVM.callee cd addr (pack mem base st cd) 0 (base + 32 * st.length + cd.size)

theorem memory {cd : TxCall} (addr base : Nat) (st : List Nat) (mem : Nat → Nat)
    (k : Nat) (lt : k < base) :
    (child cd addr mem base st).data k = mem k % 256 := by
  simp only [child,EVM.callee,pack,EVM.write,Nat.zero_add]
  rw [ite_eq_left (by omega),ite_eq_right (by omega),before _ _ _ _ lt]

theorem stack {cd : TxCall} (addr base : Nat) (st : List Nat) (mem : Nat → Nat)
    (small : ∀ x ∈ st, x < W) (i : Nat) (lt : i < st.length) :
    loadWord (child cd addr mem base st).data (base + 32*i) = st[i] := by
  induction st generalizing base mem i with
  | nil => cases lt
  | cons x xs ih =>
    cases i with
    | zero =>
      simp only [Nat.mul_zero,Nat.add_zero,List.getElem_cons_zero]
      refine Eq.trans ?_ ((Kernel.loadWord_store_same mem base x).trans
        (Nat.mod_eq_of_lt (small x (by simp))))
      unfold loadWord
      congr 1
      apply Kernel.bytesAt_congr
      intro j hj
      simp only [child,EVM.callee,pack,EVM.write,save,List.length_cons,Nat.zero_add]
      rw [ite_eq_left (by omega),ite_eq_right (by omega),before _ _ _ _ (by omega),Nat.mod_mod]
    | succ i =>
      have same : child cd addr mem base (x::xs) =
          child cd addr (storeWord mem base x) (base+32) xs := by
        simp only [child,pack,save,List.length_cons,
          show base+32*(xs.length+1) = base+32+32*xs.length by omega]
      rw [same,show base+32*(i+1) = base+32+32*i by omega,List.getElem_cons_succ]
      exact ih _ _ (fun a ha => small a (List.mem_cons_of_mem _ ha)) _ _

theorem calldata {cd : TxCall} (addr base : Nat) (st : List Nat) (mem : Nat → Nat)
    (real : cd.Padded) (room : base + 32 * st.length + cd.size < W)
    (offset : Nat) (small : offset < W) :
    loadWord (child cd addr mem base st).data (shifted (base+32*st.length) offset) =
      loadWord cd.data offset :=
  at_word real room (payload real mem base st) small addr

end Tarn.Tx.PackedCall
