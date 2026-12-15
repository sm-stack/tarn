import Packing

open leanSphincs.Spec Adder Adder.Surface
-- The first 14 bytes identify the keypair. A WOTS address packs another seven
-- bytes before the step byte, while a tree address ends in two 32-bit fields.
namespace Bridge

def base (a : Loc) := wor (wshl 248 a.level) (wshl 184 a.tree)
def keyed (a : Loc) := wor (base a) (wshl 144 a.key)
def headBytes (a : Loc) (t : Nat) :=
  be 1 a.level ++ be 8 a.tree ++ be 1 t ++ be 4 a.key

structure Small (a : Loc) : Prop where
  level : a.level < 256
  tree : a.tree < 2^64
  key : a.key < 2^32

theorem join (x y n : Nat) (hy : y < 2^n) :
    wor (x * 2^n) y = x * 2^n + y := by
  change x * 2^n ||| y = _
  rw [Nat.mul_comm, Nat.two_pow_add_eq_or_of_lt hy]

theorem header_word (a : Loc) (t : Nat) (ha : Small a) (ht : t < 256) :
    wor (keyed a) (wshl 176 t) =
      a.level*2^248 + a.tree*2^184 + t*2^176 + a.key*2^144 := by
  obtain ⟨hl,hr,hk⟩ := ha
  unfold keyed base wshl
  simp only [show ∀ x y, wor x y = x ||| y from fun _ _ => rfl,
    show 248 < 256 by decide, show 184 < 256 by decide, show 144 < 256 by decide,
    show 176 < 256 by decide, ite_true]
  rw [Nat.or_assoc, Nat.or_comm (_ * 2^144 % _) _, ← Nat.or_assoc]
  have pack (x y n : Nat) (hy : y < 2^n) : x * 2^n ||| y = x * 2^n + y :=
    join (x := x) (y := y) (n := n) (hy := hy)
  rw [Nat.mod_eq_of_lt (show a.level*2^248 < 2^256 by omega),
    Nat.mod_eq_of_lt (show a.tree*2^184 < 2^256 by omega),
    Nat.mod_eq_of_lt (show t*2^176 < 2^256 by omega),
    Nat.mod_eq_of_lt (show a.key*2^144 < 2^256 by omega),
    pack (x := _) (y := _) (n := _) (hy := by omega), show a.level*2^248+a.tree*2^184 =
      (a.level*2^64+a.tree)*2^184 by omega, pack (x := _) (y := _) (n := _) (hy := by omega),
    show (a.level*2^64+a.tree)*2^184+t*2^176 =
      ((a.level*2^64+a.tree)*256+t)*2^176 by omega, pack (x := _) (y := _) (n := _) (hy := by omega)]

theorem header_eq (s : Nat) (a : Loc) (t : Nat)
    (ha : Small a) (ht : t < 256) :
    input (header ⟨s, keyed a⟩ t) = headBytes a t := by
  have packed := header_word (a := a) (t := t) (ha := ha) (ht := ht)
  obtain ⟨hl,hr,hk⟩ := ha
  change input (⟨wor (keyed a) (wshl 176 t)⟩ : BytesN 14) = _
  rw [input_high, packed]
  apply be_inj
  · simp [headBytes, high, be_length]
  · simp only [high_number, headBytes, number_append, be_length, number_be]
    omega

theorem zero_suffix : input Bytes8.zero = be 4 0 ++ be 4 0 := by decide

theorem fors_suffix (x : Nat) (hx : x < 2^32) :
    input (Bytes8.ofU32 x) = be 4 0 ++ be 4 x := by
  rw [Bytes8.ofU32, input_high]
  apply be_inj
  · simp [high, be_length]
  · rw [high_number, number_append, be_length, number_be, number_be, wshl, ite_eq_left (by decide)]
    omega

theorem chain_header (a : Loc) (ha : Small a) (i : Nat) (hi : i < 40) :
    input (⟨wor (keyed a) (wshl 112 i)⟩ : BytesN 21) =
      headBytes a 0 ++ input (Bytes7.ofU32 i) := by
  obtain ⟨hl,ht,hk⟩ := ha
  have h := header_word (a := a) (t := 0) (ha := ⟨hl,ht,hk⟩) (ht := by decide)
  simp only [show wshl 176 0 = 0 by decide,
    show ∀ x, wor x 0 = x from fun x => Nat.or_zero x] at h
  have packed : keyed a = (a.level*2^104 + a.tree*2^40 + a.key)*2^144 := by
    rw [h]
    omega
  rw [input_high, packed, wshl, ite_eq_left (by decide), Nat.mod_eq_of_lt (by omega),
    join (x := _) (y := i*2^112) (n := 144) (hy := by omega), Bytes7.ofU32, input_high]
  apply be_inj
  · simp [high, headBytes, be_length]
  · simp only [high_number, number_append, headBytes, be_length, number_be,
      high_len _ (by decide : 7 ≤ 32), wshl, show 224 < 256 by decide, ite_true]
    omega

theorem chain_suffix (i j : Nat) (hi : i < 40) (hj : j < 15) :
    input (Bytes7.ofU32 i) ++ input (Adder.Surface.UInt8.ofNat j) = be 4 i ++ be 4 j := by
  have last : input (Adder.Surface.UInt8.ofNat j) = (be 32 j).drop 31 := by
    simp [input, KeccakPart.parts, Adder.Surface.UInt8.ofNat,
      List.take_of_length_le, be_length]
  rw [Bytes7.ofU32, input_high, last]
  apply be_inj
  · simp [high, be_length]
  · simp only [number_append, high_number, number_drop, List.length_drop, be_length,
      number_be, wshl, show 224 < 256 by decide, ite_true]
    omega

theorem tree_suffix (z x : Nat) (hz : z ≤ 20) (hx : x < 2^32) :
    input (Bytes8.tree z x) = be 4 z ++ be 4 (x / 2^z) := by
  have div : x * 2^(192-z) / 2^192 = x / 2^z := by
    conv => lhs; rhs; rw [show 192 = 192-z+z by omega, pow_add]
    rw [← Nat.div_div_eq_div_mul, Nat.mul_div_cancel _ (by positivity)]
  have lt : x * 2^(192-z) < 2^224 := by
    have le : 2^(192-z) ≤ (2:Nat)^192 := Nat.pow_le_pow_right (by decide) (by omega)
    exact lt_of_le_of_lt (Nat.mul_le_mul_left x le) (by omega)
  have small := Nat.div_le_self x (2^z)
  rw [Bytes8.tree, input_high, show wsub 192 z = 192-z by unfold wsub; omega,
    wshl, wshl, ite_eq_left (by decide), ite_eq_left (by omega),
    Nat.mod_eq_of_lt (show z*2^224 < 2^256 by omega),
    Nat.mod_eq_of_lt (show x*2^(192-z) < 2^256 by omega), join (x := _) (y := _) (n := _) (hy := lt)]
  apply be_inj
  · simp [high, be_length]
  · simp only [high_number, number_append, be_length, number_be]
    omega

end Bridge
