/- WOTS+C endpoints, leaf compression and the authentication path.
   The hash law is the only assumption on the call's environment. -/
import Sum

open leanXMSS leanXMSS.Spec Tarn Tarn.Surface
namespace Bridge
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000

theorem join (x y n : Nat) (hy : y < 2^n) :
    wor (x * 2^n) y = x * 2^n + y := by
  change x * 2^n ||| y = _
  rw [Nat.mul_comm, Nat.two_pow_add_eq_or_of_lt hy]

theorem header_eq (t e : Nat) (ht : t < 256) (he : e < 2^32) :
    input (header t e) = be 1 0 ++ be 8 0 ++ be 1 t ++ be 4 e := by
  rw [header, input_high, opOr, opShl, opShl, wshl, wshl, ite_eq_left (by decide),
    ite_eq_left (by decide), Nat.mod_eq_of_lt (show t*2^176 < 2^256 by omega),
    Nat.mod_eq_of_lt (show e*2^144 < 2^256 by omega), join (hy := by omega)]
  apply be_inj
  · simp [high, be_length]
  · simp only [high_number, number_append, be_length, number_be]
    omega

theorem zero_suffix : input Bytes8.zero = be 4 0 ++ be 4 0 := by decide
theorem chain_suffix (i j : Nat) (hi : i < 80) (hj : j < 3) :
    input (Bytes7.ofU32 i) ++ input (Tarn.Surface.UInt8.ofNat j) = be 4 i ++ be 4 j := by
  have last : input (Tarn.Surface.UInt8.ofNat j) = (be 32 j).drop 31 := by
    simp [input, KeccakPart.parts, Tarn.Surface.UInt8.ofNat,
      List.take_of_length_le, be_length]
  rw [Bytes7.ofU32, input_high, last]
  apply be_inj
  · simp [high, be_length]
  · simp only [number_append, high_number, number_drop, List.length_drop, be_length,
      number_be, wshl, show 224 < 256 by decide, ite_true]
    omega

theorem tree_suffix (z x : Nat) (hz : z ≤ 32) (hx : x < 2^32) :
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

theorem fold_high (l : List Nat) (v : Nat)
    (step : Nat → Nat → Nat) (f : Bytes → Nat → Bytes)
    (hs : ∀ i ∈ l, ∀ w, high 20 (step i w) = f (high 20 w) i) :
    high 20 (l.foldl (fun w i => step i w) v) = l.foldl f (high 20 v) := by
  induction l generalizing v with
  | nil => rfl
  | cons i l ih =>
    rw [List.foldl_cons, List.foldl_cons, ih _ (fun _ h => hs _ (List.mem_cons_of_mem _ h)),
      hs i (by simp)]

theorem bit_zero (x i : Nat) :
    (x &&& 2^i) = 0 ↔ x / 2^i % 2 = 0 := by
  have h : x.testBit i = false ↔ x / 2^i % 2 = 0 := by
    rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_false_iff_not]
    omega
  rw [← h]
  constructor
  · intro eq
    simpa [Nat.testBit_two_pow] using congrArg (fun y => Nat.testBit y i) eq
  · intro eq
    apply Nat.eq_of_testBit_eq
    intro j
    by_cases hij : i = j
    · subst j; simp [eq]
    · simp [hij]

theorem run_th (p a x : Bytes) :
    run concrete (th p a x) = (hash (p ++ a ++ x)).take 20 := by
  rw [th, run_map, run_hash concrete concrete_forward]
  rfl

-- Split the word at the low edge of digit i. The quotient of the
-- complemented word ends in the base-4 complement of that digit.
theorem complement_digit (d i : Nat) (hd : d < 2^256) (hi : i < 80) :
    digit (wnot d) i = 3 - digit d i := by
  let x := 2^(256 - 2*(i+1))
  have hx : 0 < x := by unfold x; positivity
  have split : 2^256 = x * (4 * 2^(2*i)) := by
    unfold x
    rw [show (4:Nat) = 2^2 by decide, ← pow_add, ← pow_add,
      show 256 - 2*(i+1) + (2 + 2*i) = 256 by omega]
  rw [split] at hd
  have lt : d / x < 4 * 2^(2*i) := (Nat.div_lt_iff_lt_mul hx).mpr (by rwa [Nat.mul_comm])
  change (2^256 - 1 - d) / x % 4 = 3 - d / x % 4
  rw [split, Nat.sub_sub, Nat.add_comm 1 d, Nat.mul_sub_div _ _ _ hd]
  omega

variable (cd : Call) (hc : Matches cd) (seed e : Nat) (he : e < 2^32)
include hc he

theorem endpoint_eq (d i : Nat) (hd : d < 2^256) (hi : i < 80) :
    high 20 (endpoint cd seed (wshl 144 e) (wnot d) 348 i) =
      run concrete (Spec.chain (high 20 seed) e i (slice (dataOf cd) (348+20*i) 20)
        (digit d i) 3) := by
  have cascade : endpoint cd seed (wshl 144 e) (wnot d) 348 i =
      foldRange (digit d i) 3 (cd (348+20*i)) (fun j h =>
        digest cd (node seed, header 0 e, Bytes7.ofU32 i, Tarn.Surface.UInt8.ofNat j, node h)) := by
    have shift : wand (wshr (wsub 254 (wmul 2 i)) (wnot d)) 3 = digit (wnot d) i := by
      rw [show wsub 254 (wmul 2 i) = 256-2*(i+1) by unfold wsub wmul; omega,
        wshr, ite_eq_left (by omega)]
      exact mask _ 2
    have addr : (⟨wshl 144 e⟩ : BytesN 14) = header 0 e := by
      change _ = (⟨0 ||| wshl 144 e⟩ : BytesN 14)
      rw [Nat.zero_or]
    have bound : digit d i < 4 := Nat.mod_lt _ (by decide)
    rw [endpoint, fold_eq]
    simp only [opAdd, opMul, opSub, opShr, opAnd, shift, complement_digit d i hd hi, addr,
      show wadd 348 (wmul 20 i) = 348+20*i by unfold wadd wmul; omega]
    generalize digit d i = k at *
    interval_cases k <;> rfl
  rw [cascade, fold_eq, Spec.chain, run_fold, ← read_high _ _ (by decide : 20 ≤ 32)]
  apply fold_high
  intro j hj w
  have hj' : j < 3 := by have := List.mem_range'.mp hj; omega
  simp only [hash_node cd hc, input_pair, input_node, header_eq _ _ (by decide : 0 < 256) he,
    run_th, adrs, CHAIN, List.append_assoc]
  rw [← List.append_assoc (input (Bytes7.ofU32 i)), chain_suffix i j hi hj']
  simp only [List.append_assoc]

theorem leaf_eq (d : Nat) (hd : d < 2^256) :
    high 20 (leaf cd seed (wshl 144 e) (wnot d) 348) =
    (hash (high 20 seed ++ adrs WOTS_PK e ++
      ((List.range 80).map (fun i => run concrete (Spec.chain (high 20 seed) e i
        (slice (dataOf cd) (348+20*i) 20) (digit d i) 3))).flatten)).take 20 := by
  rw [leaf, hash_node cd hc]
  simp only [input_pair, input_node, input_map, opAdd, opShl, opOr,
    show (⟨wor (wshl 176 1) (wshl 144 e)⟩ : BytesN 14) = header 1 e by rfl,
    header_eq _ _ (by decide : 1 < 256) he,
    zero_suffix]
  have split80 : List.range 80 = List.range 40 ++ (List.range 40).map (40+·) :=
    @List.range_add 40 40
  rw [split80, List.map_append, List.map_map, List.flatten_append]
  have lo := List.map_congr_left (l := List.range 40)
    (fun i hi => endpoint_eq cd hc seed e he d i hd (by have := List.mem_range.mp hi; omega))
  have upper (i : Nat) (hi : i ∈ List.range 40) :
      high 20 (endpoint cd seed (wshl 144 e) (wnot d) 348 (wadd 40 i)) =
      run concrete (Spec.chain (high 20 seed) e (40+i)
        (slice (dataOf cd) (348+20*(40+i)) 20) (digit d (40+i)) 3) := by
    have := List.mem_range.mp hi
    rw [show wadd 40 i = 40+i by unfold wadd; omega, endpoint_eq cd hc seed e he d _ hd (by omega)]
  rw [lo, List.map_congr_left upper]
  simp only [Function.comp_def, WOTS_PK, adrs, List.append_assoc]

theorem climb_eq (start : Nat) :
    high 20 (_root_.climb cd seed e 1948 start) =
    run concrete (Spec.climb (treeNode (high 20 seed)) (high 20 start) e
      ((List.range 32).map fun i => slice (dataOf cd) (1948+20*i) 20)) := by
  rw [_root_.climb, fold_eq, Nat.sub_zero, ← List.range_eq_range', Spec.climb,
    run_fold, zip_indices, List.foldl_map]
  apply fold_high
  intro i hi w
  replace hi := List.mem_range.mp hi
  have dir : (wand e (wshl i 1) != 0) = true ↔ ¬ e/2^i%2 = 0 := by
    have small : 2^i < (2:Nat)^256 := Nat.pow_lt_pow_right (by decide) (by omega)
    rw [wshl, ite_eq_left (by omega), one_mul, Nat.mod_eq_of_lt small, bne_iff_ne]
    exact not_congr (bit_zero e i)
  have z : wadd i 1 = i+1 := by unfold wadd; omega
  have off : wadd 1948 (wmul 20 i) = 1948+20*i := by unfold wadd wmul; omega
  simp only [hash_node cd hc, input_pair, input_node, header_eq _ _ (by decide : 2 < 256)
      (by decide : 0 < 2^32), opAdd, opMul, opShl, opAnd, z,
    tree_suffix _ _ (by omega : i+1 ≤ 32) he, off, dir, ite_not, treeNode, run_th]
  by_cases b : e/2^i%2 = 0 <;>
    simp only [b, ite_true, ite_false, read_high _ _ (by decide : 20 ≤ 32),
      TREE, adrs, List.append_assoc]

end Bridge
