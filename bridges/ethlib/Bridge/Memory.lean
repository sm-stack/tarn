import Bridge.Words

namespace Osaka
open EthLib.Base EthLib.Execution.Evm Adder

def bytes (b : ByteArray) := b.data.toList.map UInt8.toNat
def mem (b : ByteArray) (i : Nat) := (bytes b).getD i 0

@[simp] theorem length_bytes (b : ByteArray) : (bytes b).length = b.size := by simp [bytes]
@[simp] theorem bytes_empty : bytes .empty = [] := rfl
@[simp] theorem bytes_append (b c : ByteArray) : bytes (b ++ c) = bytes b ++ bytes c := by
  simp [bytes, ByteArray.data_append]
@[simp] theorem bytes_zero (n : Nat) :
    bytes ⟨Array.replicate n 0⟩ = List.replicate n 0 := by simp [bytes]
theorem bytes_extract (b : ByteArray) (i j : Nat) :
    bytes (b.extract i j) = ((bytes b).drop i).take (j-i) := by
  simp [bytes, ByteArray.data_extract, Array.toList_extract, List.extract, List.map_take,
    List.map_drop]

@[simp] theorem mem_mod (b : ByteArray) (i : Nat) : mem b i % 256 = mem b i := by
  unfold mem bytes
  rw [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases b.data.toList[i]? with
  | none => rfl
  | some x => exact Nat.mod_eq_of_lt x.toNat_lt

@[simp] theorem len_at (f : Nat → Nat) (o n : Nat) : (bytesAt f o n).length = n := by
  induction n generalizing o <;> simp [bytesAt, *]

theorem get_at (f : Nat → Nat) (o n i : Nat) :
    (bytesAt f o n)[i]? = if i < n then some (f (o+i) % 256) else none := by
  induction n generalizing i o with
  | zero => simp [bytesAt]
  | succ n ih =>
    cases i <;> simp [bytesAt, ih, Nat.add_assoc, Nat.add_comm 1]

def Fits (b : ByteArray) (o n : Nat) := n = 0 ∨ o + n ≤ b.size

theorem slice {b : ByteArray} {o n : Nat} (h : Fits b o n) :
    bytes (memoryReadBytes b o n) = bytesAt (mem b) o n := by
  unfold memoryReadBytes
  split
  · subst n; rfl
  rw [bytes_extract, Nat.add_sub_cancel_left]
  apply List.ext_getElem?
  intro i
  rw [List.getElem?_take, List.getElem?_drop, get_at, mem_mod]
  split
  · rw [mem, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by
      rw [length_bytes]; unfold Fits at h; omega)]
    rfl
  · rfl

theorem padded (b : ByteArray) (o n : Nat) :
    bytes (bufferBytes b o n) = bytesAt (mem b) o n := by
  let x := b.extract o (o+n)
  have inside : (if o < b.size then b.extract o (min (o+n) b.size) else ByteArray.empty) = x := by
    unfold x
    split
    · ext1
      simp [ByteArray.data_extract, Array.extract_eq_extract_right]; omega
    · rw [ByteArray.extract_eq_empty_iff.mpr (by omega)]
  unfold bufferBytes
  rw [inside]
  have sz : x.size = min (o+n) b.size - o := ByteArray.size_extract
  have ex : bytes x = ((bytes b).drop o).take n := by
    simp [x, bytes_extract]
  have pad : bytes (if x.size = n then x else x ++ ⟨Array.replicate (n-x.size) 0⟩) =
      bytes x ++ List.replicate (n-x.size) 0 := by
    split
    · rename_i he; simp [he]
    · simp
  rw [pad]
  apply List.ext_getElem?
  intro i
  rw [get_at, mem_mod]
  by_cases hi : i < (bytes x).length
  · rw [List.getElem?_append_left hi, ex, List.getElem?_take, List.getElem?_drop]
    rw [length_bytes] at hi
    rw [mem, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [length_bytes]; omega)]
    split <;> rfl
  · rw [List.getElem?_append_right (Nat.le_of_not_lt hi), List.getElem?_replicate,
        length_bytes]
    rw [length_bytes] at hi
    split <;> split <;> try omega
    · rw [mem, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [length_bytes]; omega)]
      rfl
    · rfl

@[simp] theorem size_extend (b : ByteArray) (n : Nat) :
    (memoryExtend b n).size = b.size + n := by
  rw [← length_bytes]
  unfold memoryExtend
  split <;> simp [*]

@[simp] theorem mem_extend (b : ByteArray) (n : Nat) :
    mem (memoryExtend b n) = mem b := by
  funext i
  unfold memoryExtend mem
  split
  · rfl
  rw [bytes_append, bytes_zero, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD]
  by_cases h : i < (bytes b).length
  · rw [List.getElem?_append_left h]
  · rw [List.getElem?_append_right (Nat.le_of_not_lt h), List.getElem?_replicate,
        List.getElem?_eq_none (Nat.le_of_not_lt h)]
    split <;> rfl

theorem write {b v : ByteArray} {o : Nat} (h : Fits b o v.size) :
    (memoryWrite b o v).size = b.size ∧
    mem (memoryWrite b o v) =
      fun i => if o ≤ i ∧ i < o + v.size then mem v (i-o) else mem b i := by
  unfold Fits at h
  unfold memoryWrite
  split
  · rename_i hv
    simp [hv]
    funext i; rw [ite_eq_right (by omega)]
  have ho : o + v.size ≤ b.size := by omega
  rw [ByteArray.copySlice_eq_append, Nat.zero_add, ByteArray.extract_zero_size,
      ByteArray.size_data, Nat.sub_zero, Nat.min_self, ByteArray.size_data]
  constructor
  · simp only [ByteArray.size_append, ByteArray.size_extract]; omega
  funext i
  unfold mem
  simp only [bytes_append, bytes_extract, Nat.sub_zero, List.drop_zero,
    List.getD_eq_getElem?_getD, List.append_assoc]
  have l : ((bytes b).take o).length = o := by simp; omega
  by_cases a : i < o
  · rw [List.getElem?_append_left (by omega), List.getElem?_take, ite_eq_left a,
        ite_eq_right (by omega)]
  rw [List.getElem?_append_right (by omega), l]
  by_cases c : i < o + v.size
  · rw [List.getElem?_append_left (by rw [length_bytes]; omega), ite_eq_left (by omega)]
  rw [List.getElem?_append_right (by rw [length_bytes]; omega), length_bytes,
      List.getElem?_take, List.getElem?_drop, ite_eq_right (show ¬ (o ≤ i ∧ i < o+v.size) by omega)]
  split
  · rw [show o + v.size + (i - o - v.size) = i by omega]
  · rw [List.getElem?_eq_none (by rw [length_bytes]; omega)]

def grow (m : ByteArray) (rs : List (U256 × U256)) :=
  memoryExtend m (extendMemory m.size rs).expandBy

@[simp] theorem mem_grow (m : ByteArray) (rs) : mem (grow m rs) = mem m := mem_extend ..

theorem growth (m : ByteArray) (rs : List (U256 × U256)) (h : m.size % 32 = 0) :
    (grow m rs).size % 32 = 0 ∧
    ∀ p ∈ rs, Fits (grow m rs) p.1.toNat p.2.toNat := by
  have aux (n : Nat) (hn : n % 32 = 0) :
      let k := n + (extendMemory n rs).expandBy
      n ≤ k ∧ k % 32 = 0 ∧ ∀ p ∈ rs, p.2.toNat = 0 ∨ p.1.toNat + p.2.toNat ≤ k := by
    induction rs generalizing n with
    | nil => simp [extendMemory, hn]
    | cons p ps ih =>
      obtain ⟨a,b⟩ := p
      have hc : ceil32 n = n := by simp [ceil32, WORD_BYTES, hn]
      have hu (w : Nat) : w ≤ ceil32 w ∧ ceil32 w % 32 = 0 := by
        unfold ceil32 WORD_BYTES
        split <;> omega
      have hw := hu (a.toNat + b.toNat)
      simp only [extendMemory, hc, List.forall_mem_cons]
      split
      · subst b; exact ⟨(ih n hn).1, (ih n hn).2.1, .inl rfl, (ih n hn).2.2⟩
      split
      · exact ⟨(ih n hn).1, (ih n hn).2.1, .inr (by have := (ih n hn).1; omega), (ih n hn).2.2⟩
      · have t := ih _ hw.2
        dsimp only at t ⊢
        rw [show n + (ceil32 (a.toNat + b.toNat) - n +
            (extendMemory (ceil32 (a.toNat + b.toNat)) ps).expandBy) =
            ceil32 (a.toNat + b.toNat) + (extendMemory (ceil32 (a.toNat + b.toNat)) ps).expandBy by omega]
        exact ⟨by omega, t.2.1, .inr (by omega), t.2.2⟩
  simp only [grow, Fits, size_extend]
  exact (aux _ h).2

end Osaka
