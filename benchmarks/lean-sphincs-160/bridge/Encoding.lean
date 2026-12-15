module
public import Oracle

@[expose] public section
open leanSphincs.Spec
namespace Bridge

theorem snoc (xs : Bytes) (b : UInt8) :
    toNat (xs ++ [b]) = 256 * toNat xs + b.toNat := by
  simp [toNat]

theorem bound (xs : Bytes) : toNat xs < 256 ^ xs.length := by
  induction xs using List.reverseRecOn with
  | nil => decide
  | append_singleton xs b ih =>
    rw [snoc, List.length_append, List.length_singleton, pow_succ]
    have := b.toNat_lt
    omega

theorem be_succ (n x : Nat) :
    be (n + 1) x = be n (x / 256) ++ [x.toUInt8] := by
  unfold be
  rw [List.range_succ_eq_map, List.reverse_cons, List.map_append,
    ← List.map_reverse, List.map_map]
  simp [Function.comp_def, Nat.div_div_eq_div_mul, pow_succ', Nat.succ_eq_add_one]

theorem roundtrip (xs : Bytes) : be xs.length (toNat xs) = xs := by
  induction xs using List.reverseRecOn with
  | nil => rfl
  | append_singleton xs b ih =>
    rw [List.length_append, List.length_singleton, be_succ, snoc]
    have := b.toNat_lt
    rw [show (256 * toNat xs + b.toNat) / 256 = toNat xs by omega, ih]
    congr 2
    apply UInt8.toNat_inj.mp
    simp

theorem be_length (width x : Nat) : (be width x).length = width := by simp [be]

theorem number_be (width x : Nat) : toNat (be width x) = x % 256^width := by
  induction width generalizing x with
  | zero => simp [be, toNat, Nat.mod_one]
  | succ w ih =>
    rw [be_succ, snoc, ih, pow_succ', ← Nat.mod_mul_right_div_self]
    change 256 * _ + x % 256 = _
    rw [← Nat.mod_mod_of_dvd x (dvd_mul_right 256 (256^w))]
    omega

theorem number_append (l r : Bytes) :
    toNat (l ++ r) = toNat l * 256^r.length + toNat r := by
  induction r using List.reverseRecOn with
  | nil => simp [toNat]
  | append_singleton r b ih =>
    rw [← List.append_assoc, snoc, ih, snoc, List.length_append, List.length_singleton,
      pow_succ, Nat.mul_add, Nat.mul_comm 256 (toNat l * _), Nat.mul_assoc]
    omega

theorem number_take (xs : Bytes) (n : Nat) :
    toNat (xs.take n) = toNat xs / 256^(xs.length - n) := by
  have eq := number_append (xs.take n) (xs.drop n)
  rw [List.take_append_drop, List.length_drop, Nat.add_comm] at eq
  have lt := bound (xs.drop n)
  rw [List.length_drop] at lt
  conv => rhs; lhs; rw [eq]
  rw [Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt lt, Nat.zero_add]

theorem number_drop (xs : Bytes) (n : Nat) :
    toNat (xs.drop n) = toNat xs % 256^(xs.length - n) := by
  have eq := number_append (xs.take n) (xs.drop n)
  rw [List.take_append_drop, List.length_drop, Nat.add_comm] at eq
  have lt := bound (xs.drop n)
  rw [List.length_drop] at lt
  conv => rhs; lhs; rw [eq]
  rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt lt]

theorem be_inj {l r : Bytes} (len : l.length = r.length) (eq : toNat l = toNat r) :
    l = r := by
  simpa only [roundtrip] using congrArg₂ be len eq

end Bridge
