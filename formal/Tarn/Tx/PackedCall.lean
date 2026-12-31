/- Calldata in the continuation of an ordered frame. Its header holds
   the saved memory and stack. The visible part must still have the
   original size and zero padding, even for a load at the largest word. -/
import Tarn.Tx.Remote
import Tarn.Proof.Sound

namespace Tarn.Tx.PackedCall

/-- ADD, DUP1, PUSH header, GT, PUSH0, SUB, OR. Overflow gives an
    offset in the padding rather than a place in the saved state. -/
def shifted (header offset : Nat) : Nat :=
  let a := wadd header offset
  wor (wsub 0 (wlt a header)) a

theorem at_byte {cd : TxCall} {mem : Nat → Nat} {header offset : Nat}
    (real : cd.Padded) (room : header + cd.size < W)
    (data : ∀ i, i < cd.size → mem (header+i) = cd.data i)
    (small : offset < W) (addr i : Nat) :
    (EVM.callee cd addr mem 0 (header+cd.size)).data (shifted header offset + i) = cd.data (offset+i) := by
  obtain ⟨_,bytes,pad⟩ := real
  by_cases fits : header + offset < W
  · have moved : shifted header offset = header + offset := by
      change (W + 0 - (if (header+offset)%W < header then 1 else 0)) % W ||| (header+offset)%W = _
      rw [Nat.mod_eq_of_lt fits,ite_eq_right (by omega),Nat.add_zero,Nat.sub_zero,Nat.mod_self,Nat.zero_or]
    simp only [EVM.callee,moved,Nat.add_assoc,Nat.zero_add,Nat.add_lt_add_iff_left]
    split
    · rename_i h
      rw [data _ h,Nat.mod_eq_of_lt (bytes _)]
    · exact (pad _ (by omega)).symm
  · have wrapped : wadd header offset < header := by
      change (header+offset)%W < header
      rw [Nat.mod_eq_sub_mod (by omega : W ≤ header+offset),Nat.mod_eq_of_lt (by omega : header+offset-W < W)]
      omega
    have beyond : W-1 ≤ shifted header offset := by
      change W-1 ≤ (W + 0 - (if wadd header offset < header then 1 else 0)) % W ||| wadd header offset
      rw [ite_eq_left wrapped]
      change W-1 ≤ (W + 0 - 1)%W ||| _
      rw [Nat.add_zero,Nat.mod_eq_of_lt (by unfold W; omega : W-1 < W)]
      exact Nat.left_le_or
    simp only [EVM.callee]
    rw [ite_eq_right (by omega),pad _ (by omega)]

theorem at_word {cd : TxCall} {mem : Nat → Nat} {header offset : Nat}
    (real : cd.Padded) (room : header + cd.size < W)
    (data : ∀ i, i < cd.size → mem (header+i) = cd.data i)
    (small : offset < W) (addr : Nat) :
    loadWord (EVM.callee cd addr mem 0 (header+cd.size)).data (shifted header offset) =
      loadWord cd.data offset := by
  unfold loadWord
  congr 1
  exact Kernel.bytesAt_congr _ _ _ fun i _ => congrArg (· % 256) (at_byte real room data small addr i)

theorem size {header n : Nat} (room : header+n < W) :
    wsub ((header+n)%W) header = n := by
  rw [Nat.mod_eq_of_lt room]
  change (W + (header+n) - header)%W = n
  rw [show W + (header+n) - header = W+n by omega,Nat.add_mod_left,Nat.mod_eq_of_lt (by omega)]

end Tarn.Tx.PackedCall
