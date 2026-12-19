module
public import Encoding

@[expose] public section
open leanXMSS.Spec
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

end Bridge
