module
public import Encoding

@[expose] public section
open leanSphincs.Spec
namespace Bridge

abbrev Data := Nat → UInt8

def slice (data : Data) (pos len : Nat) : Bytes :=
  (List.range len).map (fun i => data (pos + i))

@[simp] theorem slice_length (data : Data) (pos len : Nat) :
    (slice data pos len).length = len := by simp [slice]

theorem slice_add (data : Data) (pos : Nat)
    (a b : Nat) : slice data pos (a+b) = slice data pos a ++ slice data (pos+a) b := by
  simp [slice, List.range_add, List.map_map, Function.comp_def, Nat.add_assoc]

theorem take_slice (data : Data) (pos : Nat)
    {n k : Nat} (h : k ≤ n) : (slice data pos n).take k = slice data pos k := by
  rw [← Nat.add_sub_of_le h, slice_add, List.take_append_of_le_length (by simp)]
  simp [List.take_of_length_le]

theorem drop_slice (data : Data) (pos : Nat)
    {n k : Nat} (h : k ≤ n) : (slice data pos n).drop k = slice data (pos+k) (n-k) := by
  conv => lhs; rw [← Nat.add_sub_of_le h, slice_add]
  rw [List.drop_append_of_le_length (by simp), List.drop_eq_nil_of_le (by simp), List.nil_append]

theorem flatten_slices (data : Data) (pos : Nat)
    (width count : Nat) :
    ((List.range count).map fun i => slice data (pos + width*i) width).flatten =
      slice data pos (width*count) := by
  induction count with
  | zero => simp [slice]
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.flatten_append, ih,
      Nat.mul_succ, slice_add]
    simp

def ChunkLaw : Prop := ∀ {n : Nat}, 0 < n → ∀ l : List Bytes,
  (∀ x ∈ l, x.length = n) → chunks l.flatten n = l

theorem chunks_slice (law : ChunkLaw) (data : Data)
    (pos width count : Nat) (hw : 0 < width) :
    chunks (slice data pos (width*count)) width =
      (List.range count).map fun i => slice data (pos + width*i) width := by
  rw [← flatten_slices]
  apply law hw
  simp

theorem zip_indices {α : Type} (n : Nat) (f : Nat → α) :
    ((List.range n).map f).zipIdx = (List.range n).map (fun i => (f i,i)) := by
  refine List.ext_getElem (by simp) fun i _ _ => ?_
  simp

theorem zip_maps {α β : Type} (n : Nat) (f : Nat → α) (g : Nat → β) :
    ((List.range n).map f).zip ((List.range n).map g) =
      (List.range n).map (fun i => (f i, g i)) := by
  refine List.ext_getElem (by simp) fun i _ _ => ?_
  simp

theorem get_digit (n : Nat) (f : Nat → Nat) {i : Nat} (hi : i < n) :
    ((List.range n).map f).getD i 0 = f i := by
  simp [List.getD_eq_getElem?_getD, hi]

theorem digest_indices (bytes : Bytes) (h : bytes.length = 32) :
    toNat ((bytes.drop 22).take 4) % 2^25 * 2^5 + (bytes.getD 26 0).toNat % 2^5 =
      toNat bytes / 2^48 % 2^25 * 32 + toNat bytes / 2^40 % 32 := by
  have hv : toNat ((bytes.drop 26).take 1) = (bytes.getD 26 0).toNat := by
    have hi : 26 < bytes.length := by omega
    rw [List.take_one, List.head?_drop, List.getElem?_eq_getElem hi, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hi]
    simp [toNat]
  rw [← hv, number_take, number_take, number_drop, number_drop, List.length_drop,
    List.length_drop, h]
  norm_num
  omega

theorem fors_bits (bytes : Bytes) (h : bytes.length = 32)
    (i : Nat) (hi : i < 17) :
    toNat (bytes.take 22) / 2^(176 - 10*(i+1)) % 2^10 =
      toNat bytes / 2^(246 - 10*i) % 1024 := by
  rw [number_take, h, Nat.div_div_eq_div_mul]
  rw [show 256^(32-22) = 2^80 by decide, ← pow_add,
      show 80 + (176 - 10*(i+1)) = 246 - 10*i by omega]
  rfl

end Bridge
