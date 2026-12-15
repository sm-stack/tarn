import Address

open leanSphincs.Spec Adder Adder.Surface
-- Relate the EVM's path decisions and shared hash chains to byte-list folds.
namespace Bridge

set_option maxHeartbeats 1200000

section
open Adder.Surface.View
theorem opAdd (x y : Nat) : x + y = wadd x y := rfl
theorem opMul (x y : Nat) : x * y = wmul x y := rfl
theorem opSub (x y : Nat) : x - y = wsub x y := rfl
theorem opShl (x y : Nat) : x <<< y = wshl y x := rfl
theorem opShr (x y : Nat) : x >>> y = wshr y x := rfl
theorem opAnd (x y : Nat) : x &&& y = wand x y := rfl
theorem opOr (x y : Nat) : x ||| y = wor x y := rfl
end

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

theorem div_index (c s h z : Nat) (hz : z ≤ h) :
    (c*2^h+s) / 2^z = c*2^(h-z) + s/2^z := by
  conv => lhs; lhs; lhs; rhs; rw [← Nat.sub_add_cancel hz, pow_add]
  rw [← Nat.mul_assoc, Nat.add_comm, Nat.add_mul_div_right _ _ (by positivity), Nat.add_comm]

theorem parity (c s h i : Nat) (hi : i < h) :
    (c*2^h+s) / 2^i % 2 = s / 2^i % 2 := by
  rw [div_index (hz := hi.le), show h-i = h-i-1+1 by omega, pow_succ, ← Nat.mul_assoc,
    Nat.add_comm, Nat.add_mul_mod_self_right]

theorem climb_eq (cd : Call) (hc : Matches cd)
    (seed : Nat) (a : Loc) (ha : Small a) (t : Nat) (ht : t < 256)
    (h c s pos v : Nat) (hh : h ≤ 20) (hx : c*2^h+s < 2^32) (hp : pos < 2^80) :
    high 20 (climbPath (cd := cd) (a := ⟨seed, keyed a⟩) (tag := t) (levels := h)
      (index := c*2^h+s) (pos := pos) (leaf := v)) =
    pathValue (node := fun z i => compress (high 20 seed)
        (addr (a := a) (tag := t) (i := z) (j := c*2^(h-z)+i)))
      (index := s) (value := high 20 v)
      (path := (List.range h).map fun i => slice (dataOf cd) (pos+20*i) 20) := by
  rw [climbPath, fold_eq, Nat.sub_zero, ← List.range_eq_range', pathValue, zip_indices,
    List.foldl_map]
  apply fold_high
  intro i hi w
  replace hi := List.mem_range.mp hi
  have z : wadd i 1 = i+1 := by unfold wadd; omega
  have off : wadd pos (wmul S160.n i) = pos+20*i := by unfold wadd wmul S160.n; omega
  have dir : (wand (c*2^h+s) (wshl i 1) != 0) = true ↔ ¬ s/2^i%2 = 0 := by
    have small : 2^i < (2:Nat)^256 := Nat.pow_lt_pow_right (by decide) (by omega)
    rw [wshl, ite_eq_left (by omega), one_mul, Nat.mod_eq_of_lt small, bne_iff_ne]
    change (c*2^h+s &&& 2^i) ≠ 0 ↔ _
    rw [ne_eq, bit_zero, parity (hi := hi)]
  simp only [hash_node cd hc, input_pair, input_node, header_eq (ha := ha) (ht := ht),
    opAdd, opMul, opShl, opAnd, z, tree_suffix (hz := show i+1 ≤ 20 by omega) (hx := hx),
    div_index (hz := show i+1 ≤ h by omega), off, dir, ite_not]
  by_cases b : s/2^i%2 = 0 <;>
    simp only [b, ite_true, ite_false, read_high _ _ (by decide : 20 ≤ 32),
      compress, addr, adrs, headBytes, List.append_assoc]

theorem digit_shift (d k i : Nat) (bound : k+i < 40) :
    digit (wshl (4*k) d) i = digit d (k+i) := by
  unfold digit wshl
  rw [ite_eq_left (by omega)]
  let n := 256 - 4*(i+1)
  have dv : 16 ∣ 2^(256-n) := by
    change 2^4 ∣ 2^(256-n)
    exact pow_dvd_pow _ (by unfold n; omega)
  have split : 2^256 = 2^(256-n) * 2^n := by
    rw [← pow_add, Nat.sub_add_cancel (by unfold n; omega)]
  rw [split, Nat.mod_mul_left_div_self, Nat.mod_mod_of_dvd _ dv,
    show n = (256-4*(k+i+1)) + 4*k by omega,
    pow_add, Nat.mul_div_mul_right _ _ (by positivity)]

def part (cd : Call) (seed : Nat) (a : Loc)
    (pos d i : Nat) :=
  endValue (seed := high 20 seed) (a := a) (i := i) (start := digit d i)
    (value := slice (dataOf cd) (pos+4+20*i) 20)

theorem cascade_eq (cd : Call) (seed address : Nat)
    (pos digits i : Nat) (hi : i < 40) :
    endpoint (cd := cd) (seed := seed) (address := address) (pos := pos)
      (digits := digits) (i := i) =
    foldRange (lo := digit digits i) (hi := 15) (init := cd (wadd pos (wadd 4 (wmul S160.n i))))
      (step := fun j h => digest cd (node seed, (⟨address⟩ : BytesN 21),
        Adder.Surface.UInt8.ofNat j, node h)) := by
  have hd : digit digits i < 16 := Nat.mod_lt _ (by decide)
  rw [endpoint, fold_eq]
  simp only [nibble digits i hi]
  generalize digit digits i = k at *
  interval_cases k <;> rfl

theorem end_eq (cd : Call) (hc : Matches cd)
    (seed : Nat) (a : Loc) (ha : Small a)
    (pos d k i : Nat) (hp : pos < 2^80) (hi : k+i < 40) :
    high 20 (endpoint (cd := cd) (seed := seed)
      (pos := wadd (wmul S160.n k) pos) (digits := wshl (wmul 4 k) d) (i := i)
      (address := wor (keyed a) (wshl 112 (wadd k i)))) =
    part (cd := cd) (seed := seed) (a := a) (pos := pos) (d := d) (i := k+i) := by
  have off : wadd (wadd (wmul S160.n k) pos) (wadd 4 (wmul S160.n i)) = pos+4+20*(k+i) := by
    unfold wadd wmul S160.n; omega
  rw [cascade_eq (hi := by omega), fold_eq, show wmul 4 k = 4*k by unfold wmul; omega,
    digit_shift (bound := hi), part, endValue, ← read_high _ _ (by decide : 20 ≤ 32)]
  simp only [off, show wadd k i = k+i by unfold wadd; omega]
  apply fold_high
  intro j hj w
  have hj' : j < 15 := by have := List.mem_range'.mp hj; omega
  simp only [hash_node cd hc, input_pair, input_node, chain_header (ha := ha) (hi := hi),
    List.append_assoc]
  rw [← List.append_assoc (input (Bytes7.ofU32 (k+i))), chain_suffix (hi := hi) (hj := hj')]
  simp only [compress, addr, adrs, headBytes, List.append_assoc]

end Bridge
