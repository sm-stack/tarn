/- What a frame's code holds after the checked instructions: the image a
   constructor installs, then ABI words. Both stay symbolic, so a check
   never evaluates them. The lemmas here carry a decision about the closed
   instructions over to the whole code. The semantics stay in Machine. -/
import Tarn.Tx.Machine
import Tarn.Proof.WordBounds
import Tarn.Proof.Sound

namespace Tarn.Tx
open Kernel

/-- The latest returndata and the bytes that follow the checked code. -/
structure Extra where
  ret : List Nat := []
  image : List Nat := []
  args : List Nat := []

def Extra.full (x : Extra) (code : List Nat) := code ++ (x.image ++ x.args)

theorem Extra.full_ret (code ret : List Nat) : Extra.full ⟨ret,[],[]⟩ code = code := by
  simp [Extra.full]

/-- Word `i` of some bytes, zeros past their end. -/
def wordAt (bs : List Nat) (i : Nat) : Nat := loadWord (fun k => bs.getD k 0) (32*i)

/-- What RETURN of these bytes ends in: words where they are whole words. -/
def output (bs : List Nat) (s : Own) : Run :=
  if bs.length % 32 = 0 then .pure (readWords (fun k => bs.getD k 0) 0 (bs.length/32)) s
  else .raw bs s

/-- The bytes a successful run returns, whichever form it ends in. -/
def returnedBytes : Run → Option (List Nat × Own)
  | .pure ws s => some (wordsBytes ws,s)
  | .raw bs s => some (bs,s)
  | _ => none

theorem returned_output {bs : List Nat} (h : ∀ b ∈ bs, b < 256) (s : Own) :
    returnedBytes (output bs s) = some (bs,s) := by
  unfold output
  split
  · rename_i whole
    have len : 32 * (bs.length/32) = bs.length := by omega
    have eq := bytesAt_cut (fun k => bs.getD k 0) bs bs.length 0 0 (by omega) (fun j hj => by
      simp only [Nat.zero_add]
      rw [getD_of_lt _ hj]
      exact Nat.mod_eq_of_lt (h _ (List.getElem_mem hj)))
    rw [List.drop_zero,List.take_length] at eq
    rw [returnedBytes,← bytesAt_words,len,eq]
  · rfl

private theorem readWords_congr {f g : Nat → Nat} : ∀ (n a b : Nat),
    (∀ k, k < 32*n → f (a+k) % 256 = g (b+k) % 256) → readWords f a n = readWords g b n
  | 0, _, _, _ => rfl
  | n+1, a, b, h => by
    rw [readWords,readWords]
    have word : loadWord f a = loadWord g b := by
      unfold loadWord
      rw [bytesAt_congr 32 a b (fun i hi => h i (by omega))]
    rw [word]
    exact congrArg _ <| readWords_congr n _ _ fun k hk => by
      have := h (32+k) (by omega)
      rwa [← Nat.add_assoc,← Nat.add_assoc] at this

/-- RETURN hands over the bytes of memory. -/
theorem output_mem (f : Nat → Nat) (o len : Nat) (s : Own) :
    output (bytesAt f o len) s =
      if len % 32 = 0 then .pure (readWords f o (len/32)) s else .raw (bytesAt f o len) s := by
  unfold output
  rw [bytesAt_length]
  split
  · congr 1
    refine readWords_congr _ _ _ fun k hk => ?_
    rw [Nat.zero_add,bytesAt_getD f len o k (by omega),Nat.mod_mod]
  · rfl

theorem drop_append {α} : ∀ (n : Nat) (a b : List α), n ≤ a.length →
    drop n (a ++ b) = drop n a ++ b
  | 0, _, _, _ => rfl
  | n+1, [], _, h => absurd h (by simp)
  | n+1, _ :: a, b, h => drop_append n a b (by simpa using h)

private theorem drop_end {α} : ∀ (n : Nat) (a : List α), a.length ≤ n → drop n a = []
  | 0, [], _ => rfl
  | 0, _ :: _, h => absurd h (by simp)
  | n+1, [], _ => rfl
  | n+1, _ :: a, h => drop_end n a (by simpa using h)

private theorem splitN_append {α} : ∀ (n : Nat) (a b : List α) {x y},
    splitN n a = some (x,y) → splitN n (a ++ b) = some (x,y ++ b)
  | 0, _, _, _, _, h => by cases h; rfl
  | n+1, [], _, _, _, h => by cases h
  | n+1, c :: a, b, _, _, h => by
    rw [splitN] at h
    split at h <;> try contradiction
    rename_i eq
    cases h
    rw [List.cons_append,splitN,splitN_append n a b eq]

theorem decode_append {bs : List Nat} {p} (h : decode bs = some p) (t : List Nat) :
    decode (bs ++ t) = some p := by
  cases bs with
  | nil => cases h
  | cons op rest =>
    rw [List.cons_append]
    rw [decode] at h ⊢
    split
    · rename_i push
      rw [ite_eq_left push] at h
      split at h <;> try contradiction
      rename_i eq
      rw [splitN_append _ _ t eq]
      exact h
    · rename_i push
      rw [ite_eq_right push] at h
      exact h

theorem decode_drop {code : List Nat} {pc p} (h : decode (drop pc code) = some p) (t : List Nat) :
    decode (drop pc (code ++ t)) = some p := by
  by_cases lt : pc < code.length
  · rw [drop_append pc code t (Nat.le_of_lt lt)]
    exact decode_append h t
  · rw [drop_end pc code (Nat.le_of_not_lt lt)] at h
    cases h

private theorem extension_push {op : Nat} (h : 0x5f ≤ op ∧ op ≤ 0x7f) (rest : List Nat) :
    extension (op :: rest) = none := by
  unfold extension
  split <;> first | rfl | (rename_i eq; injection eq; omega) | skip
  rename_i eq
  injection eq
  subst_vars
  rw [ite_eq_right (by omega)]

theorem fetch_append {code : List Nat} {pc p} (h : fetch code pc = some p) (t : List Nat) :
    fetch (code ++ t) pc = some p := by
  unfold fetch at h ⊢
  by_cases lt : pc < code.length
  · rw [drop_append pc code t (Nat.le_of_lt lt)]
    generalize drop pc code = bs at h
    unfold decodeAt at h ⊢
    cases hd : decode bs with
    | some q => rw [decode_append hd]; rw [hd] at h; exact h
    | none =>
      rw [hd] at h
      cases bs with
      | nil => cases h
      | cons op rest =>
        by_cases push : 0x5f ≤ op ∧ op ≤ 0x7f
        · rw [extension_push push] at h; cases h
        · have same : decode (op :: rest ++ t) = none := by
            rw [decode] at hd
            rw [ite_eq_right push] at hd
            rw [List.cons_append,decode,ite_eq_right push]
            exact hd
          rw [same]
          have ext : extension (op :: rest ++ t) = extension (op :: rest) := by
            rw [List.cons_append]
            unfold extension
            split <;> simp_all
          rw [ext]
          exact h
  · rw [drop_end pc code (Nat.le_of_not_lt lt)] at h
    cases h

private theorem jumpdests_append (t : List Nat) (d : Nat) : ∀ (bs : List Nat) (pc skip : Nat),
    elem d (jumpdests bs pc skip) = true → elem d (jumpdests (bs ++ t) pc skip) = true
  | [], _, _, h => by cases h
  | _ :: bs, pc, skip+1, h => by
    rw [List.cons_append,jumpdests] at *
    exact jumpdests_append t d bs _ _ h
  | op :: bs, pc, 0, h => by
    rw [List.cons_append]
    unfold jumpdests at h ⊢
    dsimp only at h ⊢
    split at h
    · rename_i dest
      rw [ite_eq_left dest]
      unfold elem at h ⊢
      split at h
      · rename_i eq; rw [ite_eq_left eq]
      · rename_i eq; rw [ite_eq_right eq]
        exact jumpdests_append t d bs _ _ h
    · rename_i dest
      rw [ite_eq_right dest]
      exact jumpdests_append t d bs _ _ h

theorem dest_append {code : List Nat} {d} (h : isDest code d = true) (t : List Nat) :
    isDest (code ++ t) d = true := jumpdests_append t d code 0 0 h

private theorem getD_append (a b : List Nat) (k : Nat) :
    (a ++ b).getD (a.length + k) 0 = b.getD k 0 := by
  simp [List.getD_eq_getElem?_getD,List.getElem?_append_right]

private theorem getD_left {a : List Nat} (b : List Nat) {k : Nat} (h : k < a.length) :
    (a ++ b).getD k 0 = a.getD k 0 := by
  simp [List.getD_eq_getElem?_getD,List.getElem?_append_left h]

theorem Extra.fetch (x : Extra) {code : List Nat} {pc p} (h : Tx.fetch code pc = some p) :
    Tx.fetch (x.full code) pc = some p := fetch_append h _

theorem Extra.dest (x : Extra) {code : List Nat} {d} (h : isDest code d = true) :
    isDest (x.full code) d = true := dest_append h _

/-- CODECOPY of the word at place `i` after the image, read back. -/
theorem arg_word (x : Extra) (code : List Nat) (i : Nat) (mem : Nat → Nat) :
    loadWord (copyCode (x.full code) (code.length + x.image.length + 32*i) 0 32 mem) 0 =
      wordAt x.args i := by
  rw [loadWord_copy_same]
  unfold wordAt loadWord
  rw [bytesAt_congr 32 0 (32*i)]
  intro k _
  rw [getD_drop,Extra.full,Nat.zero_add,Nat.add_assoc,Nat.add_assoc,getD_append,getD_append]

/-- CODECOPY of the image below the words already in memory. -/
theorem image_bytes (x : Extra) (code : List Nat) (n : Nat) (mem : Nat → Nat) :
    bytesAt (copyCode (x.full code) code.length 0 x.image.length mem) 0 (x.image.length + 32*n) =
      x.image.map (· % 256) ++ wordsBytes (readWords mem x.image.length n) := by
  rw [bytesAt_add,← bytesAt_words]
  congr 1
  · rw [← bytesAt_list (fun k => x.image.getD k 0) x.image 0 (fun i _ => by rw [Nat.zero_add])]
    refine bytesAt_congr _ _ _ fun k hk => ?_
    simp only [copyCode]
    rw [ite_eq_left ⟨Nat.zero_le _,by omega⟩,Nat.zero_add,Nat.sub_zero,Nat.mod_mod,Extra.full,
      getD_append,getD_left _ hk]
  · refine bytesAt_congr _ _ _ fun k hk => ?_
    simp only [copyCode]
    rw [ite_eq_right (by omega),Nat.zero_add]

/-- Word `i` of a frame's own bytes past its code. Past their end it reads
    zeros, as CODECOPY does. -/
def codeArg (args : List Nat) (i : Nat) : Tx U256 := fun _ s =>
  .pure ⟨wordAt args i,loadWord_lt _ _⟩ s

/-- What a constructor returns: the image and then the immutable words. -/
def deploy (image words : List Nat) : Tx (List Nat) := fun _ s =>
  output (image.map (· % 256) ++ wordsBytes words) s

/-- Bytes that follow the code, such as another contract's initcode, and
    then ABI words. -/
def embed (image words : List Nat) : List Nat := image.map (· % 256) ++ wordsBytes words

theorem wordsBytes_lt : ∀ (ws : List Nat), ∀ b ∈ wordsBytes ws, b < 256
  | [], _, h => by cases h
  | _ :: ws, b, h => by
    rcases List.mem_append.mp h with h | h
    · exact bytesOf_lt _ _ b h
    · exact wordsBytes_lt ws b h

theorem wordsBytes_length : ∀ ws : List Nat, (wordsBytes ws).length = 32 * ws.length
  | [] => rfl
  | w :: ws => by
    rw [wordsBytes,List.length_append,bytesOf_length,wordsBytes_length ws,List.length_cons]
    omega

theorem embed_length (image words : List Nat) :
    (embed image words).length = image.length + 32 * words.length := by
  rw [embed,List.length_append,List.length_map,wordsBytes_length]

/-- For an image of bytes these are the image and then the words. -/
theorem embed_eq {image : List Nat} (bytes : ∀ b ∈ image, b < 256) (words : List Nat) :
    embed image words = image ++ wordsBytes words := by
  unfold embed
  rw [(List.map_congr_left fun b h => Nat.mod_eq_of_lt (bytes b h)).trans (List.map_id image)]

/-- ABI words appended to the code are the words the constructor reads. -/
theorem wordAt_words (t : List Nat) : ∀ (ws : List Nat) (i : Nat) (h : i < ws.length),
    wordAt (wordsBytes ws ++ t) i = ws[i] % W
  | w :: ws, 0, _ => by
    unfold wordAt loadWord
    have head := bytesAt_cut (fun k => (wordsBytes (w :: ws) ++ t).getD k 0) (bytesOf 32 w) 32 0 0
      (by rw [bytesOf_length]; exact Nat.le_refl _) (fun j hj => by
        have hj : j < (bytesOf 32 w).length := by rw [bytesOf_length]; omega
        rw [Nat.zero_add,wordsBytes,List.append_assoc,getD_left _ hj,getD_of_lt _ hj]
        exact Nat.mod_eq_of_lt (bytesOf_lt _ _ _ (List.getElem_mem hj)))
    rw [List.drop_zero,List.take_of_length_le (by rw [bytesOf_length]; exact Nat.le_refl _)] at head
    rw [Nat.mul_zero,head,beNat_bytesOf]
    rfl
  | w :: ws, i+1, h => by
    rw [List.getElem_cons_succ,← wordAt_words t ws i (by simpa using h)]
    unfold wordAt loadWord
    rw [bytesAt_congr 32 (32*(i+1)) (32*i)]
    intro k _
    rw [wordsBytes,List.append_assoc,show 32*(i+1)+k = (bytesOf 32 w).length + (32*i+k) by
      rw [bytesOf_length]; omega,getD_append]

/-- The bytes a constructor hands to the chain, for any image of bytes. -/
theorem returned_deploy {image : List Nat} (bytes : ∀ b ∈ image, b < 256) (words : List Nat)
    (cd : TxCall) (s : Own) :
    returnedBytes (deploy image words cd s) = some (image ++ wordsBytes words,s) := by
  unfold deploy
  have same : image.map (· % 256) = image := by
    exact (List.map_congr_left fun b h => Nat.mod_eq_of_lt (bytes b h)).trans (List.map_id image)
  rw [same,returned_output]
  intro b h
  rcases List.mem_append.mp h with h | h
  · exact bytes b h
  · exact wordsBytes_lt _ b h

end Tarn.Tx
