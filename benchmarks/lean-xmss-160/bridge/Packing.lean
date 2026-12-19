import Export
import Layout

open leanXMSS.Spec Tarn Tarn.Surface
-- Translate Tarn's left-aligned words and slices to upstream big-endian bytes.
namespace Bridge

def dataOf (cd : Call) : Data := fun i => (cd.data i).toUInt8
def high (n w : Nat) := (be 32 w).take n

def Matches (cd : Call) : Prop :=
  ∀ bs, cd.chain.hash bs = toNat (hash (bs.map Nat.toUInt8))

theorem word_be (x : Nat) : (wordBytes x).map Nat.toUInt8 = be 32 x := by
  apply List.ext_getElem
  · simp [wordBytes, be]
  intro i h _
  simp [wordBytes] at h
  simp [wordBytes, be, List.getElem_reverse]
  apply UInt8.toNat_inj.mp
  simp

theorem data_slice (cd : Call) (pos n : Nat) :
    bytesAt cd.data pos n = (slice (dataOf cd) pos n).map UInt8.toNat := by
  induction n generalizing pos with
  | zero => rfl
  | succ n ih =>
    rw [bytesAt, ih]
    conv => rhs; rw [Nat.add_comm, slice_add, List.map_append]
    simp [slice, dataOf]

theorem read_word (cd : Call) (pos : Nat) :
    cd.word pos = toNat (slice (dataOf cd) pos 32) := by
  have aux (xs : Bytes) (a : Nat) : beNat (xs.map UInt8.toNat) a =
      xs.foldl (fun k b => 256*k+b.toNat) a := by
    induction xs generalizing a <;> simp [beNat, *, Nat.mul_comm]
  rw [Call.word, Tarn.loadWord, data_slice, aux]
  rfl

theorem read_high (cd : Call) (pos : Nat) {n : Nat} (hn : n ≤ 32) :
    high n (cd.word pos) = slice (dataOf cd) pos n := by
  have eq := roundtrip (slice (dataOf cd) pos 32)
  rw [slice_length] at eq
  rw [high, read_word, eq, take_slice _ _ hn]

def input [KeccakPart α] (x : α) : Bytes :=
  (KeccakPart.parts x).flatMap fun p => ((be 32 p.1).drop p.2.1).take p.2.2

theorem input_pair [KeccakPart α] [KeccakPart β] (x : α) (y : β) :
    input (x,y) = input x ++ input y := by
  simp only [input, KeccakPart.parts, List.flatMap_append]

theorem input_high {n : Nat} (x : Nat) :
    input (⟨x⟩ : BytesN n) = high n x := by
  simp [input, KeccakPart.parts, high]

theorem input_node (x : Nat) : input (node x) = high 20 x := input_high x

theorem input_nat (x : Nat) : input x = be 32 x := by
  simp [input, KeccakPart.parts, List.take_of_length_le, be_length]

theorem input_map (n : Nat) (f : Nat → Nat) :
    input (mapRange n (fun i => node (f i))) =
      ((List.range n).map (fun i => high 20 (f i))).flatten := by
  have tab {α : Type} (g : Nat → α) (s k : Nat) :
      Read.tabulate g s k = (List.range' s k).map g := by
    induction k generalizing s <;> simp [Read.tabulate, List.range'_succ, *]
  simp [input, KeccakPart.parts, Read.packedPartsOf, mapRange, tab, List.range_eq_range',
    List.flatMap_def, Function.comp_def, node, high]

theorem hash_input (cd : Call) (hc : Matches cd) [KeccakPart α] (x : α) :
    Tarn.Surface.digest cd x = toNat (hash (input x)) := by
  have cuts (l : List (Nat × Nat × Nat)) :
      (cutBytes (l.map Prod.fst) (l.map Prod.snd)).map Nat.toUInt8 =
        l.flatMap fun p => ((be 32 p.1).drop p.2.1).take p.2.2 := by
    induction l with
    | nil => rfl
    | cons p l ih =>
      simp only [List.map_cons, cutBytes, List.map_append, List.map_take, List.map_drop,
        word_be, ih, List.flatMap_cons]
  unfold Tarn.Surface.digest keccakOf Call.hashParts
  rw [hc, cuts]
  apply Nat.mod_eq_of_lt
  have h := bound (hash (input x))
  rw [hash_length] at h
  exact h

theorem hash_node (cd : Call) (hc : Matches cd) [KeccakPart α] (x : α) :
    high 20 (Tarn.Surface.digest cd x) = (hash (input x)).take 20 := by
  rw [hash_input cd hc, high, ← hash_length (input x), roundtrip]

theorem fold_eq (lo hi : Nat) (v : Nat) (step : Nat → Nat → Nat) :
    foldRange (lo := lo) (hi := hi) (init := v) (step := step) =
    (List.range' lo (hi-lo)).foldl (fun a i => step i a) v := by
  unfold foldRange
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  have eq := List.forIn_pure_yield_eq_foldl (m := Id) (l := List.range' lo (hi-lo)) step v
  simp only [Std.Legacy.Range.size, Nat.add_sub_cancel, Nat.div_one]
  exact eq

theorem high_len {n : Nat} (w : Nat) (h : n ≤ 32) : (high n w).length = n := by
  simp [high, be_length, h]

theorem high_number (n w : Nat) :
    toNat (high n w) = w % 2^256 / 256^(32-n) := by
  rw [high, number_take, be_length, number_be]
  rfl

theorem mask (a n : Nat) : wand a (2^n-1) = a % 2^n :=
  Nat.and_two_pow_sub_one_eq_mod a n

section
open Tarn.Surface.View
theorem opAdd (x y : Nat) : x + y = wadd x y := rfl
theorem opMul (x y : Nat) : x * y = wmul x y := rfl
theorem opSub (x y : Nat) : x - y = wsub x y := rfl
theorem opShl (x y : Nat) : x <<< y = wshl y x := rfl
theorem opShr (x y : Nat) : x >>> y = wshr y x := rfl
theorem opAnd (x y : Nat) : x &&& y = wand x y := rfl
theorem opOr (x y : Nat) : x ||| y = wor x y := rfl
end
end Bridge
