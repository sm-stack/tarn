/- Relocating a table into a STOP-prefixed account. Even a one-byte
   entry copies a whole word. Compare the full scratch window including
   the bytes just past the table, with zero padding at the end of code. -/
import Tarn.Tx.Remote

namespace Tarn.Tx.PackedCall

def sameBytes : Nat → List Nat → List Nat → Bool
  | 0,_,_ => true
  | n+1,a,b => Nat.beq (a.headD 0) (b.headD 0) && sameBytes n a.tail b.tail

private theorem sameAt : ∀ {n a b}, sameBytes n a b = true → ∀ i, i < n →
    a.getD i 0 = b.getD i 0
  | _+1,a,b,h,0,_ => by
    have e := Nat.eq_of_beq_eq_true (Bool.and_eq_true_iff.mp h).1
    cases a <;> cases b <;> exact e
  | n+1,a,b,h,i+1,lt => by
    have e := sameAt (n := n) (a := a.tail) (b := b.tail)
      (Bool.and_eq_true_iff.mp h).2 i (Nat.lt_of_succ_lt_succ lt)
    cases a <;> cases b <;> exact e

def tableAt (code data : List Nat) (base dest len : Nat) : Bool :=
  sameBytes (len+31) (code.drop base) (data.drop dest)

theorem tableAt_ok {code data : List Nat} {base dest len offset : Nat}
    (ok : tableAt code data base dest len = true) (inBounds : offset < len)
    (mem : Nat → Nat) :
    EVM.write mem 0 32 (EVM.bytesFrom data (dest+offset)) = copyCode code (base+offset) 0 32 mem := by
  funext k
  simp only [EVM.write,EVM.bytesFrom,copyCode,Nat.zero_add,Nat.sub_zero]
  split
  · have h := sameAt ok (offset+k) (by omega)
    simp only [List.getD_eq_getElem?_getD,List.getElem?_drop,← Nat.add_assoc] at h
    simp only [List.getD_eq_getElem?_getD,h]
  · rfl

theorem relocated {cd : TxCall} {code page data : List Nat}
    {base dest len offset pc pc' addr : Nat} {mem : Nat → Nat}
    {st : List Nat} {own : Own} {ret : List Nat}
    (ok : tableAt code data base dest len = true) (inBounds : offset < len)
    (dec : EVM.fetch page pc = some (.extcodecopy,pc')) (small : addr < 2^160)
    (pin : cd.chain.codeAt addr = data) (known : data ≠ []) :
    EVM.step cd page (EVM.frame ⟨pc,addr::0::(dest+offset)::32::st,mem⟩ own ret) =
      .next (EVM.frame ⟨pc',st,copyCode code (base+offset) 0 32 mem⟩ own ret) := by
  rw [step_rom dec small pin known,tableAt_ok ok inBounds]

end Tarn.Tx.PackedCall
