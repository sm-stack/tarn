import Tarn.SolidityABI

namespace SolidityABI
@[simp] theorem unpack (xs : Bytes) : (pack xs).data.toList = xs := by simp [pack]
@[simp] theorem repack (a : ByteArray) : pack a.data.toList = a := by cases a; simp [pack]
@[simp] theorem len (n x : Nat) : (be n x).length = n := by simp [be]

theorem number_be (n x : Nat) (h : x < 256^n) : number (be n x) = x := by
  induction n generalizing x with
  | zero => simp at h; subst x; rfl
  | succ n ih =>
    have s : be (n+1) x = be n (x/256) ++ [x.toUInt8] := by
      unfold be
      rw [List.range_succ_eq_map, List.reverse_cons, List.map_append,
        ← List.map_reverse, List.map_map]
      simp [Function.comp_def, Nat.div_div_eq_div_mul, Nat.pow_succ', Nat.succ_eq_add_one]
    rw [s,number,List.foldl_append]
    change 256 * number (be n (x/256)) + x % 256 = x
    rw [ih _ ((Nat.div_lt_iff_lt_mul (by decide)).mpr (by rwa [← Nat.pow_succ]))]
    omega
end SolidityABI
