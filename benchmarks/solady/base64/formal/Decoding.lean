-- SPDX-License-Identifier: MIT
/- The inverse operation. The last group contributes as many bytes as
   its length and the last two characters say, even for misplaced pads. -/
import Encoding

namespace Base64
open Tarn hiding dispatch
open Tarn.Tx

def plainLength (bs : List Nat) : Nat :=
  let n := bs.length
  if n % 4 = 0 then
    3*(n/4) - ((if bs.getD (n-2) 0 = 61 then 1 else 0) + (if bs.getD (n-1) 0 = 61 then 1 else 0))
  else 3*(n/4) + (n%4-1)

def chunk (bs : List Nat) (i : Nat) : List Nat :=
  (three (bs.getD (4*i) 0) (bs.getD (4*i+1) 0) (bs.getD (4*i+2) 0)
    (bs.getD (4*i+3) 0)).take (plainLength bs - 3*i)

def plain (bs : List Nat) : List Nat :=
  (List.range ((plainLength bs+2)/3)).flatMap (chunk bs)

theorem plain_length (bs : List Nat) : (plain bs).length = plainLength bs := by
  have len (n : Nat) : ((List.range n).flatMap (chunk bs)).length = min (3*n) (plainLength bs) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.length_append, ih, chunk,
        List.length_take, show (three _ _ _ _).length = 3 from rfl]
      omega
  rw [plain, len, Nat.min_eq_right (by omega)]

private theorem size_le (bs : List Nat) : plainLength bs ≤ bs.length ∧
    4*(plainLength bs) ≤ 3*bs.length := by
  unfold plainLength
  dsimp only
  split
  · exact ⟨Nat.le_trans (Nat.sub_le ..) (by omega),
      Nat.le_trans (Nat.mul_le_mul_left _ (Nat.sub_le ..)) (by omega)⟩
  · constructor <;> omega

private theorem size_exact (off : Nat) (bs : List Nat) (cd : TxCall)
    (lies : bytesAt cd.data off bs.length = bs) (short : bs.length < 2^64)
    (lo : 32 ≤ off) (hi : off < 2^128) (empty : bs.length = 0 → cd.toCall.word (off-32) = 0) :
    decodedSize bs.length (cd.toCall.word (wsub (wadd off bs.length) 32)) = plainLength bs := by
  rw [add_eq (by omega), sub_eq (by omega) (by omega)]
  by_cases z : bs.length = 0
  · rw [z, Nat.add_zero, empty z, List.length_eq_zero_iff.mp z]; rfl
  unfold decodedSize plainLength
  dsimp only
  rw [show wdiv bs.length 4 = bs.length/4 from rfl, show wmod bs.length 4 = bs.length%4 from rfl,
    mul_eq (by omega)]
  split
  · have at_end (j : Nat) (lt : j < 32) (k : Nat) (eq : j+k = 32) (le : k ≤ bs.length) :
        wbyte j (cd.toCall.word (off+bs.length-32)) = bs.getD (bs.length-k) 0 := by
      rw [at_byte cd _ _ lt, show off+bs.length-32+j = off+(bs.length-k) by omega]
      have h := Kernel.bytesAt_getD cd.data bs.length off (bs.length-k) (by omega)
      rw [lies] at h
      exact h.symm
    rw [at_end 30 (by decide) 2 rfl (by omega), at_end 31 (by decide) 1 rfl (by omega)]
    have bound (c : Nat) : (if c = 61 then 1 else 0) ≤ 1 := by split <;> decide
    have := bound (bs.getD (bs.length-2) 0)
    have := bound (bs.getD (bs.length-1) 0)
    rw [add_eq (by omega), sub_eq (by omega) (by omega)]
  · rw [sub_eq (by omega) (by omega), add_eq (by omega)]

private theorem shortened {x n : Nat} (lt : x < 256^3) (few : n ≤ 3) :
    let part := x / 256^(3-n)
    part < 256^n ∧ bytesOf n part = (bytesOf 3 x).take n := by
  have eq := Kernel.bytesOf_split n (3-n) x
  rw [show n+(3-n) = 3 by omega, Nat.shiftRight_eq_div_pow, Nat.pow_mul] at eq
  refine ⟨(Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide))).mpr ?_, ?_⟩
  · rw [← Nat.pow_add, show n+(3-n) = 3 by omega]
    exact lt
  · rw [eq, List.take_append_of_le_length (by simp [Kernel.bytesOf_length]), List.take_of_length_le (by
      simp [Kernel.bytesOf_length])]

private theorem next_chunk {cd : TxCall} {off : Nat} {bs : List Nat}
    (lies : bytesAt cd.data off bs.length = bs) (i : Nat) (lt : 3*i < plainLength bs) :
    let n := min (plainLength bs-3*i) 3
    let part := triple (cd.toCall.word (off+4*i)) / 256^(3-n)
    part < 256^n ∧ bytesOf n part = chunk bs i := by
  have bound := (size_le bs).2
  have h := triple_exact (cd.toCall.word (off+4*i))
  let n := min (plainLength bs-3*i) 3
  obtain ⟨few,eq⟩ := shortened (n := n) h.1 (by unfold n; omega)
  refine ⟨few,eq.trans ?_⟩
  rw [h.2, chunk, byte_given lies _ 0 (by decide) (by omega), Nat.add_zero, byte_given lies _ 1 (by decide) (by omega)]
  by_cases one : plainLength bs-3*i = 1
  · unfold n; rw [one]; rfl
  rw [byte_given lies _ 2 (by decide) (by omega)]
  by_cases two : plainLength bs-3*i = 2
  · unfold n; rw [two]; rfl
  rw [byte_given lies _ 3 (by decide) (by omega)]
  unfold n
  rw [Nat.min_eq_right (by omega), List.take_of_length_le (by exact Nat.le_refl 3),
    List.take_of_length_le (by change 3 ≤ _; omega)]

/-- A group can straddle a word boundary. Append the part that fits
    and retain the low bytes for the next turn. -/
private theorem crosses (out : List Nat) (last : U256) (start n part : Nat)
    (few : n ≤ 3) (fits : part < 256^n) (full : 32-start%32 ≤ n) :
    let room := 32-start%32
    let top := part / 256^(n-room)
    let word := wadd (wshl (8*room) last.val) top
    held (out ++ [word]) (Word256.ofNat part) ((start+n)%32) =
      held out last (start%32) ++ bytesOf n part := by
  let room := 32-start%32
  have hr : room = 32-start%32 := rfl
  have split := Kernel.bytesOf_split room (n-room) part
  rw [show room+(n-room) = n by omega, Nat.shiftRight_eq_div_pow, Nat.pow_mul] at split
  have top : part / 256^(n-room) < 256^room := by
    apply (Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide))).mpr
    rw [← Nat.pow_add, show room+(n-room) = n by omega]
    exact fits
  have join := pack_bytes (a := start%32) (x := last.val) (by omega) (by omega) top
  rw [show start%32+room = 32 by omega] at join
  have small : part < 2^256 := Nat.lt_of_lt_of_le fits (Nat.pow_le_pow_right (by decide : 0 < 256)
    (show n ≤ 32 by omega))
  dsimp only
  rw [held, words_more, pack_val, Nat.mod_eq_of_lt small, held, split,
    show (start+n)%32 = n-room by omega, join, List.append_assoc, List.append_assoc, List.append_assoc]

theorem unpack_exact (off : Nat) (bs : List Nat) (cd : TxCall) (s : Own)
    (lies : bytesAt cd.data off bs.length = bs) (short : bs.length < 2^64)
    (lo : 32 ≤ off) (hi : off < 2^128) (empty : bs.length = 0 → cd.toCall.word (off-32) = 0) :
    unpack ⟨off,bs.length⟩ cd s = output (encoded [.ofBytes (plain bs)]) s := by
  let size := plainLength bs
  have bound : size < 2^64 := Nat.lt_of_le_of_lt (size_le bs).1 short
  have few : (size+2)/3 < 2^64 := by omega
  unfold unpack
  dsimp only
  let pos := wsub (wadd off bs.length) 32
  have lastWord : argument pos cd s = .pure ⟨_,cd.toCall.word_lt pos⟩ s := rfl
  refine (bind_ok lastWord).trans ?_
  dsimp only
  rw [size_exact off bs cd lies short lo hi empty, count_eq bound, req_ok few]
  obtain ⟨b,run,same⟩ := collect (n := (size+2)/3) (cd := cd) (s := s)
    (f := fun i r => do
      let x ← argument (wadd off (wmul 4 i))
      let start := wmul 3 i
      let left := wsub size start
      let n := if left < 3 then left else 3
      let part := wshr (wmul 8 (wsub 3 n)) (triple x.val)
      let room := wsub 32 (wmod start 32)
      if room ≤ n then
        let top := wshr (wmul 8 (wsub n room)) part
        pure (.yield (r.1 ++ [wadd (wshl (wmul 8 room) r.2.val) top],Word256.ofNat part))
      else pure (.yield (r.1,Word256.ofNat (wadd (wshl (wmul 8 n) r.2.val) part))))
    (fun i => min (3*i) size % 32) (chunk bs) rfl (by
      intro i lt out last
      have here : 3*i < size := by omega
      let n := min (size-3*i) 3
      have hn : n = min (size-3*i) 3 := rfl
      let x := cd.toCall.word (off+4*i)
      let part := triple x / 256^(3-n)
      have h : part < 256^n ∧ bytesOf n part = chunk bs i := next_chunk lies i here
      let room := 32-3*i%32
      have hr : room = 32-3*i%32 := rfl
      have e : (if size-3*i < 3 then size-3*i else 3) = n := by split <;> omega
      rw [mul_eq (by omega), add_eq (by omega), Nat.min_eq_left (by omega : 3*i ≤ size),
        show min (3*(i+1)) size = 3*i+n by omega, ← h.2]
      have arg : argument (off+4*i) cd s = .pure ⟨_,cd.toCall.word_lt _⟩ s := rfl
      have hroom : wsub 32 (wmod (3*i) 32) = room := sub_eq (by decide) (by change 3*i%32 ≤ 32; omega)
      have take : wshr (wmul 8 (wsub 3 n)) (triple x) = part := by
        rw [sub_eq (by decide) (by omega), mul_eq (by omega), shr_bytes (by omega)]
      by_cases full : room ≤ n
      · let word := wadd (wshl (8*room) last.val) (part / 256^(n-room))
        refine ⟨(out ++ [word],Word256.ofNat part), (bind_ok arg).trans ?_, crosses out last _ n part (by omega) h.1 full⟩
        dsimp only
        rw [mul_eq (by omega), sub_eq (a := size) (by omega) (by omega), e, hroom, ite_eq_left full, take,
          mul_eq (by omega), sub_eq (by omega) full, mul_eq (by omega), shr_bytes (by omega)]
        rfl
      · let word : U256 := Word256.ofNat (wadd (wshl (8*n) last.val) part)
        refine ⟨(out,word), (bind_ok arg).trans ?_, ?_⟩
        · dsimp only
          rw [mul_eq (by omega), sub_eq (a := size) (by omega) (by omega), e, hroom, ite_eq_right full, take, mul_eq (by omega)]
          rfl
        · change held out word _ = _
          rw [held, held, List.append_assoc, show (3*i+n)%32 = 3*i%32+n by omega]
          apply congrArg (wordsBytes out ++ ·)
          unfold word
          rw [pack_val, show wadd (wshl (8*n) last.val) part % 2^256 =
            wadd (wshl (8*n) last.val) part from Nat.mod_mod ..]
          exact pack_bytes (by omega) (by omega) h.1)
  refine (bind_ok run).trans ?_
  rw [Nat.min_eq_right (by omega : size ≤ 3*((size+2)/3))] at same
  change finish size (size%32) b.1 b.2 cd s = _
  rw [finished _ _ _ _ _ _ (by omega), same]
  change output (wordsBytes [32,size] ++ (plain bs ++ Tx.padding (size%32))) s =
    output (wordsBytes [32] ++ ((wordsBytes [(plain bs).length] ++ plain bs ++ Tx.padding (plain bs).length) ++ [])) _
  simp only [size, plain_length, Tx.padding, Nat.mod_mod, wordsBytes, List.append_nil, List.append_assoc]

/-! ### The round trip -/

private theorem no_pad (safe : Bool) (i : Nat) : ascii safe i ≠ 61 := by
  unfold ascii
  split <;> first | omega | skip
  split <;> first | omega | skip
  split <;> first | omega | skip
  split <;> split <;> decide

private theorem original_length (bs : List Nat) (safe bare : Bool) :
    plainLength (text bs safe bare) = bs.length := by
  by_cases z : bs.length = 0
  · simp [plainLength, text_length, z, encodedLength]
  let i := (bs.length-1)/3
  have hi : 3*i < bs.length := by unfold i; omega
  have left : bs.length-3*i ≤ 3 := by unfold i; omega
  unfold plainLength
  dsimp only
  rw [text_length]
  by_cases full : encodedLength bs.length bare % 4 = 0
  · rw [ite_eq_left full]
    have len : encodedLength bs.length bare = 4*i+4 := by
      unfold encodedLength at full ⊢
      split at full <;> rename_i h
      · rw [ite_eq_left h]; omega
      · rw [ite_eq_right h]; omega
    rw [len, show 4*i+4-2 = 4*i+2 by omega, show 4*i+4-1 = 4*i+3 by omega,
      text_at _ _ _ _ _ hi (by decide), text_at _ _ _ _ _ hi (by decide)]
    have pad : bare = false ∨ bs.length-3*i = 3 := by
      unfold encodedLength at len
      cases bare
      · exact .inl rfl
      · simp only [ite_true] at len; omega
    unfold group four
    simp only [List.getD_cons_succ, List.getD_cons_zero]
    rcases (show bs.length-3*i = 1 ∨ bs.length-3*i = 2 ∨ bs.length-3*i = 3 by omega) with h|h|h
    · rw [h, pad.resolve_right (by omega)]; simp; omega
    · rw [h, pad.resolve_right (by omega)]; simp [no_pad]; omega
    · rw [h]; simp [no_pad]; omega
  · rw [ite_eq_right full]
    unfold encodedLength at full ⊢
    split at full <;> rename_i h
    · rw [ite_eq_left h]; omega
    · omega

private theorem undo (safe bare : Bool) (n a b c : Nat) (ha : a < 256) (hb : b < 256) (hc : c < 256)
    (pos : 0 < n) :
    let q := four safe bare n a b c
    (three (q.getD 0 0) (q.getD 1 0) (q.getD 2 0) (q.getD 3 0)).take n = [a,b,c].take n := by
  have inv (i : Nat) (lt : i < 64) := (alphabet safe i lt).2.2
  have first := inv (a/4) (by omega)
  unfold four
  simp only [List.getD_cons_succ, List.getD_cons_zero, three]
  by_cases one : n = 1
  · subst n
    simp only [ite_true, Nat.add_zero, first, inv (a%4*16) (by omega)]
    change [a/4*4 + a%4*16/16] = [a]
    congr 1
    omega
  rw [ite_eq_right (by omega : ¬n < 2), ite_eq_right one, first, inv (a%4*16+b/16) (by omega)]
  by_cases two : n = 2
  · subst n
    simp only [ite_true, Nat.add_zero, inv (b%16*4) (by omega)]
    change [_,_] = [a,b]
    simp only [List.cons.injEq]
    exact ⟨by omega,by omega,True.intro⟩
  rw [ite_eq_right (by omega : ¬n < 3), ite_eq_right two, inv (b%16*4+c/64) (by omega), inv (c%64) (by omega)]
  apply congrArg (List.take n)
  simp only [List.cons.injEq]
  exact ⟨by omega,by omega,by omega,True.intro⟩

/-- Both alphabets and both choices of padding recover every input byte. -/
theorem round_trip (bs : List Nat) (safe bare : Bool) (bytes : ∀ b ∈ bs, b < 256) :
    plain (text bs safe bare) = bs := by
  have byte (i : Nat) : bs.getD i 0 < 256 := by
    by_cases h : i < bs.length
    · rw [Kernel.getD_of_lt _ h]
      exact bytes _ (List.getElem_mem _)
    · rw [Kernel.getD_of_ge _ (by omega)]; decide
  have part (i : Nat) (hi : 3*i < bs.length) :
      chunk (text bs safe bare) i = (bs.drop (3*i)).take 3 := by
    unfold chunk
    have first := text_at bs safe bare i 0 hi (by decide)
    rw [Nat.add_zero] at first
    rw [original_length, first, text_at _ _ _ _ 1 hi (by decide),
      text_at _ _ _ _ 2 hi (by decide), text_at _ _ _ _ 3 hi (by decide)]
    unfold group
    rw [undo safe bare _ _ _ _ (byte _) (byte _) (byte _) (by omega)]
    apply List.ext_getElem
    · simp; omega
    intro j hj _
    simp only [List.length_take, List.length_cons, List.length_nil] at hj
    rw [List.getElem_take, List.getElem_take, List.getElem_drop]
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl|rfl|rfl <;>
      exact Kernel.getD_of_lt _ (by omega)
  have all (k : Nat) (lt : k ≤ (bs.length+2)/3) :
      (List.range k).flatMap (chunk (text bs safe bare)) = bs.take (3*k) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, ih (by omega), part k (by omega),
        Nat.mul_succ]
      have smaller : (bs.take (3*k)).length = 3*k := by rw [List.length_take, Nat.min_eq_left (by omega)]
      conv => rhs; arg 2; rw [← List.take_append_drop (3*k) bs]
      rw [List.take_append, smaller, Nat.add_sub_cancel_left, List.take_take, Nat.min_eq_right (by omega)]
  rw [plain, original_length, all _ (Nat.le_refl _), List.take_of_length_le (by omega)]

end Base64
