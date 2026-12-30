-- SPDX-License-Identifier: MIT
/- RFC 4648 on the bytes given by the caller. The short last group
   contributes two or three characters before any equals signs. -/
import Alphabet

namespace Base64
open Tarn hiding dispatch
open Tarn.Tx

def group (bs : List Nat) (safe bare : Bool) (i : Nat) : List Nat :=
  four safe bare (bs.length - 3*i) (bs.getD (3*i) 0) (bs.getD (3*i+1) 0) (bs.getD (3*i+2) 0)

def encodedLength (n : Nat) (bare : Bool) : Nat :=
  if bare then (4*n+2)/3 else 4*((n+2)/3)

def text (bs : List Nat) (safe bare : Bool) : List Nat :=
  ((List.range ((bs.length+2)/3)).flatMap (group bs safe bare)).take (encodedLength bs.length bare)

private theorem groups_length (bs : List Nat) (safe bare : Bool) (n : Nat) :
    ((List.range n).flatMap (group bs safe bare)).length = 4*n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, List.length_append, ih]
    change 4*n + 4 = _
    omega

theorem text_length (bs : List Nat) (safe bare : Bool) :
    (text bs safe bare).length = encodedLength bs.length bare := by
  rw [text, List.length_take, groups_length, Nat.min_eq_left]
  unfold encodedLength
  split <;> omega

private theorem tail_bytes (bs : List Nat) (safe bare : Bool) :
    let n := (bs.length+2)/3
    (List.range n).flatMap (group bs safe bare) ++ Tx.padding (4*n%32) =
      text bs safe bare ++ Tx.padding (encodedLength bs.length bare) := by
  let n := (bs.length+2)/3
  let all := (List.range n).flatMap (group bs safe bare)
  let size := encodedLength bs.length bare
  have hn : n = (bs.length+2)/3 := rfl
  have len : all.length = 4*n := groups_length ..
  have extra : all.drop size = List.replicate (4*n-size) 0 := by
    by_cases eq : size = 4*n
    · rw [eq, ← len, List.drop_length, Nat.sub_self]; rfl
    have bare' : bare = true := by
      unfold size encodedLength at eq
      split at eq <;> first | assumption | omega
    have short : size = (4*bs.length+2)/3 := by unfold size encodedLength; rw [ite_eq_left bare']
    have pos : n = n-1+1 := by omega
    have end_ : all = (List.range (n-1)).flatMap (group bs safe bare) ++ group bs safe bare (n-1) := by
      unfold all
      conv => lhs; rw [pos, List.range_succ, List.flatMap_append, List.flatMap_singleton]
    rw [end_, List.drop_append, List.drop_eq_nil_of_le (by rw [groups_length]; omega), List.nil_append,
      groups_length, group, four, bare']
    rcases (show bs.length - 3*(n-1) = 1 ∨ bs.length - 3*(n-1) = 2 by omega) with h | h
    · rw [h, show size-4*(n-1) = 2 by omega, show 4*n-size = 2 by omega]; rfl
    · rw [h, show size-4*(n-1) = 3 by omega, show 4*n-size = 1 by omega]; rfl
  have pad : 4*n-size + (32-(4*n%32)%32)%32 = (32-size%32)%32 := by
    unfold size encodedLength
    split <;> omega
  change all ++ _ = all.take size ++ Tx.padding size
  conv => lhs; lhs; rw [← List.take_append_drop size all, extra]
  rw [List.append_assoc, Tx.padding, List.replicate_append_replicate, pad]
  rfl

theorem byte_given {cd : TxCall} {off : Nat} {bs : List Nat} (lies : bytesAt cd.data off bs.length = bs)
    (i j : Nat) (small : j < 32) (here : i+j < bs.length) :
    wbyte j (cd.toCall.word (off+i)) = bs.getD (i+j) 0 := by
  have h := Kernel.bytesAt_getD cd.data bs.length off (i+j) here
  rw [lies] at h
  rw [at_byte cd _ _ small, Nat.add_assoc, h]

private theorem next_group {cd : TxCall} {off : Nat} {bs : List Nat}
    (lies : bytesAt cd.data off bs.length = bs) (safe bare : Bool) (i : Nat) (lt : 3*i < bs.length) :
    let x := cd.toCall.word (off+3*i)
    let q := quartet safe bare (bs.length-3*i) x
    q < 256^4 ∧ bytesOf 4 q = group bs safe bare i := by
  obtain ⟨bound,eq⟩ := quartet_exact safe bare (bs.length-3*i) _ (cd.toCall.word_lt (off+3*i))
  refine ⟨bound,eq.trans ?_⟩
  rw [byte_given lies _ 0 (by decide) (by omega), Nat.add_zero, group]
  by_cases one : bs.length-3*i = 1
  · rw [one]; rfl
  rw [byte_given lies _ 1 (by decide) (by omega)]
  by_cases two : bs.length-3*i = 2
  · rw [two]; rfl
  rw [byte_given lies _ 2 (by decide) (by omega)]

theorem count_eq {n : Nat} (short : n < 2^64) : wdiv (wadd n 2) 3 = (n+2)/3 := by
  rw [add_eq (by omega)]
  rfl

theorem encode_exact (off : Nat) (bs : List Nat) (safe bare : Bool) (cd : TxCall) (s : Own)
    (lies : bytesAt cd.data off bs.length = bs) (short : bs.length < 2^64) (room : off < 2^128) :
    encodeWith ⟨off,bs.length⟩ safe bare cd s = output (encoded [.ofBytes (text bs safe bare)]) s := by
  let n := (bs.length+2)/3
  have hn : n = (bs.length+2)/3 := rfl
  have few : n < 2^64 := by omega
  unfold encodeWith
  dsimp only
  rw [count_eq short, req_ok few]
  obtain ⟨b,run,same⟩ := collect (n := n) (cd := cd) (s := s)
    (f := fun i r => do
      let x ← argument (wadd off (wmul 3 i))
      let q := quartet safe bare (wsub bs.length (wmul 3 i)) x.val
      let last : U256 := Word256.ofNat (wadd (wshl 32 r.2.val) q)
      if wmod i 8 = 7 then pure (.yield (r.1 ++ [last.val],last)) else pure (.yield (r.1,last)))
    (fun i => 4*i%32) (group bs safe bare) rfl (by
      intro i lt out last
      have here : 3*i < bs.length := by omega
      let x := cd.toCall.word (off+3*i)
      let q := quartet safe bare (bs.length-3*i) x
      let word : U256 := Word256.ofNat (wadd (wshl 32 last.val) q)
      have eq : bytesOf (4*i%32+4) word.val = bytesOf (4*i%32) last.val ++ group bs safe bare i := by
        obtain ⟨bound,eg⟩ := next_group lies safe bare i here
        unfold word
        rw [pack_val, show wadd (wshl 32 last.val) q % 2^256 = wadd (wshl 32 last.val) q from Nat.mod_mod ..]
        exact (pack_bytes (by omega) (by decide) bound).trans (congrArg (_ ++ ·) eg)
      rw [mul_eq (by omega), add_eq (by omega), sub_eq (by omega) (by omega)]
      by_cases full : i%8 = 7
      · refine ⟨(out ++ [word.val], word), ?_, ?_⟩
        · simp only [ite_eq_left (show wmod i 8 = 7 from full)]; rfl
        · change held (out ++ [word.val]) word (4*(i+1)%32) = _
          rw [show 4*(i+1)%32 = 0 by omega, held, words_more, show bytesOf 0 word.val = [] from rfl,
            List.append_nil, held, List.append_assoc, ← eq, show 4*i%32+4 = 32 by omega]
      · refine ⟨(out,word),?_,?_⟩
        · simp only [ite_eq_right (show ¬wmod i 8 = 7 from full)]; rfl
        · change held out word (4*(i+1)%32) = _
          rw [show 4*(i+1)%32 = 4*i%32+4 by omega, held, eq, held, List.append_assoc])
  refine (bind_ok run).trans ?_
  have size : (if bare then wsub (wmul 4 n) (wsub (wmul 3 n) bs.length) else wmul 4 n) =
      encodedLength bs.length bare := by
    rw [mul_eq (by omega), mul_eq (by omega), sub_eq (a := 3*n) (by omega) (by omega), sub_eq (by omega) (by omega)]
    unfold encodedLength
    split <;> omega
  rw [size, mul_eq (by omega), finished _ _ _ _ _ _ (by change 4*n%32 < 32; omega)]
  change output (_ ++ (held b.1 b.2 (4*n%32) ++ Tx.padding (4*n%32))) s = _
  rw [same, tail_bytes]
  change output _ _ = output (wordsBytes [32] ++ ((wordsBytes [(text bs safe bare).length] ++
    text bs safe bare ++ Tx.padding (text bs safe bare).length) ++ [])) _
  simp only [text_length, wordsBytes, List.append_nil, List.append_assoc]

private theorem padded_at (xs : List Nat) (n i : Nat) :
    (xs ++ Tx.padding n).getD i 0 = xs.getD i 0 := by
  rw [List.getD_eq_getElem?_getD]
  by_cases h : i < xs.length
  · rw [List.getElem?_append_left h, List.getD_eq_getElem?_getD]
  have le := Nat.le_of_not_lt h
  rw [List.getElem?_append_right le, Kernel.getD_of_ge _ le, Tx.padding, List.getElem?_replicate]
  split <;> rfl

/-- In a bare encoding, positions past the last character read as zero. -/
theorem text_at (bs : List Nat) (safe bare : Bool) (i j : Nat) (here : 3*i < bs.length) (lt : j < 4) :
    (text bs safe bare).getD (4*i+j) 0 = (group bs safe bare i).getD j 0 := by
  have same := congrArg (fun xs => xs.getD (4*i+j) 0) (tail_bytes bs safe bare)
  rw [padded_at, padded_at] at same
  let n := (bs.length+2)/3
  rw [← same]
  have split : List.range n = List.range i ++ [i] ++ (List.range (n-(i+1))).map (i+1+·) := by
    rw [← List.range_succ, ← List.range_add, Nat.add_sub_of_le (by unfold n; omega : i+1 ≤ n)]
  change ((List.range n).flatMap _).getD _ _ = _
  rw [split, List.flatMap_append, List.flatMap_append, List.getD_eq_getElem?_getD,
    List.getElem?_append_left (by rw [← List.flatMap_append, ← List.range_succ, groups_length]; omega),
    List.getElem?_append_right (by rw [groups_length]; omega), groups_length, List.flatMap_singleton,
    Nat.add_sub_cancel_left, List.getD_eq_getElem?_getD]

end Base64
