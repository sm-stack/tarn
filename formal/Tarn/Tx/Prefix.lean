/- A page only transmits a prefix of memory. The invariant below also
   accounts for zeroes above it, so the new frame has exactly the memory
   used in the flat proof, including at uninitialized addresses. -/
import Tarn.Tx.Transfer

namespace Tarn.Tx.PackedCall
open EVM (From frame)

def Within (base : Nat) (mem : Nat → Nat) : Prop :=
  (∀ k, mem k < 256) ∧ ∀ k, base ≤ k → mem k = 0

theorem Within.empty (base : Nat) : Within base (fun _ => 0) :=
  ⟨fun _ => (by decide : 0 < 256),fun _ _ => rfl⟩

theorem Within.restore {base mem} (ok : Within base mem) : restored mem base = mem := by
  funext k
  unfold restored
  split
  · exact Nat.mod_eq_of_lt (ok.1 k)
  · exact (ok.2 k (by omega)).symm

theorem Within.store {base mem dst} (ok : Within base mem) (fits : dst+32 ≤ base) (x : Nat) :
    Within base (storeWord mem dst x) := by
  constructor
  · intro k
    unfold storeWord
    split
    · rw [List.getD_eq_getElem?_getD]
      cases h : (bytesOf 32 x)[k-dst]? with
      | none => decide
      | some b => exact Kernel.bytesOf_lt 32 x b (List.mem_of_getElem? h)
    · exact ok.1 k
  · intro k hk
    rw [Kernel.storeWord_out _ _ _ (.inr (by omega)),ok.2 k hk]

theorem Within.input {base mem dst len} (ok : Within base mem) (fits : dst+len ≤ base)
    (data : Nat → Nat) (off : Nat) : Within base (copyData data off dst len mem) := by
  constructor
  · intro k
    unfold copyData
    split
    · exact Nat.mod_lt _ (by decide)
    · exact ok.1 k
  · intro k hk
    rw [copyData,ite_eq_right (by omega),ok.2 k hk]

theorem Within.table {base mem} (ok : Within base mem) (fits : 32 ≤ base)
    (code : List Nat) (off : Nat) : Within base (copyCode code off 0 32 mem) := by
  constructor
  · intro k
    unfold copyCode
    split
    · exact Nat.mod_lt _ (by decide)
    · exact ok.1 k
  · intro k hk
    rw [copyCode,ite_eq_right (by omega),ok.2 k hk]

theorem Within.fill {base mem off} {code : List Nat} (ok : Within base mem)
    (past : code.length ≤ off) (dst len : Nat) : Within base (copyCode code off dst len mem) := by
  constructor
  · intro k
    unfold copyCode
    split
    · exact Nat.mod_lt _ (by decide)
    · exact ok.1 k
  · intro k hk
    simp only [copyCode,List.getD_eq_getElem?_getD,List.getElem?_eq_none (by omega :
      code.length ≤ off+(k-dst)),Option.getD_none,Nat.zero_mod,ok.2 k hk,ite_self]

/-- Carry the checked memory and original input into a continuation. -/
theorem Within.cross {base mem} (ok : Within base mem)
    {original cd : TxCall} {code page own ret out header addr pc entry}
    {st : List Nat} (view : Input original cd header)
    (send : crossing code page pc header base st.length addr entry = true)
    (pin : original.chain.codeAt addr = page)
    (fits : base + 32*st.length + original.size < W)
    (words : ∀ x ∈ st, x < W)
    (k : ∀ child, Input original child (base+32*st.length) →
      From child page (frame ⟨entry,st,mem⟩ EVM.blank []) (EVM.ended EVM.blank out)) :
    From cd code (frame ⟨pc,st,mem⟩ own ret) (EVM.ended own out) := by
  refine crossing_ok st mem send view.size view.room view.data fits words (by rwa [view.chain]) ?_
  rw [ok.restore]
  exact k _ (view.child addr base st mem fits)

end Tarn.Tx.PackedCall
