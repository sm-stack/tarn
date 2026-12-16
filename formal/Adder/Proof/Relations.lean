import Adder.Proof.Refine
import Adder.Proof.Simplify

/-! Word facts used by the proof layer. Intermediate values can exceed a
    word, so all operands are naturals. These lemmas interpret existing
    checks without changing their evaluation. -/

namespace Adder.Rel

open Kernel Kernel.Simplify

def eq (w v : Nat) : Prop := w = v
def maskedEq (mask w v : Nat) : Prop := w &&& mask = v &&& mask
def upper (w bound : Nat) : Prop := w ≤ bound
def congruent (m w v : Nat) : Prop := w % m = v % m

variable {w v u m n : Nat}

theorem eq.refl (w : Nat) : eq w w := rfl
theorem eq.toEq (h : eq w v) : w = v := h
theorem eq.symm (h : eq w v) : eq v w := Eq.symm h
theorem eq.trans (h : eq w v) (k : eq v u) : eq w u := Eq.trans h k
theorem eq.map (h : eq w v) (f : Nat → Nat) : eq (f w) (f v) := congrArg f h
theorem eq.masked (h : eq w v) (m : Nat) : maskedEq m w v := h.map (· &&& m)
theorem eq.mod (h : eq w v) (m : Nat) : congruent m w v := h.map (· % m)

theorem upper.refl (w : Nat) : upper w w := Nat.le_refl w
theorem upper.trans (h : upper w v) (k : upper v u) : upper w u := Nat.le_trans h k
theorem upper.lt (h : upper w (n - 1)) (hn : 0 < n) : w < n :=
  (Nat.le_sub_one_iff_lt hn).mp h
theorem upper.add (h : upper w m) (k : upper v n) : upper (w + v) (m + n) :=
  Nat.add_le_add h k
theorem upper.mul (h : upper w m) (k : upper v n) : upper (w * v) (m * n) :=
  Nat.mul_le_mul h k

theorem congruent.refl (m w : Nat) : congruent m w w := rfl
theorem congruent.symm (h : congruent m w v) : congruent m v w := Eq.symm h
theorem congruent.trans (h : congruent m w v) (k : congruent m v u) : congruent m w u :=
  Eq.trans h k
theorem congruent.mono (h : congruent m w v) (d : n ∣ m) : congruent n w v := by
  unfold congruent
  rw [← Nat.mod_mod_of_dvd w d, ← Nat.mod_mod_of_dvd v d, show w % m = v % m from h]
theorem congruent.add {x y : Nat} (h : congruent m w v) (k : congruent m x y) :
    congruent m (w + x) (v + y) := Kernel.add_congr h k
theorem congruent.mul {x y : Nat} (h : congruent m w v) (k : congruent m x y) :
    congruent m (w * x) (v * y) := Kernel.mul_congr h k

theorem congruent.exact (h : congruent m w v) (hm : 0 < m)
    (hw : upper w (m - 1)) (hv : upper v (m - 1)) : eq w v := by
  unfold congruent at h
  rwa [Nat.mod_eq_of_lt (hw.lt hm), Nat.mod_eq_of_lt (hv.lt hm)] at h

theorem maskedEq.refl (m w : Nat) : maskedEq m w w := rfl
theorem maskedEq.symm (h : maskedEq m w v) : maskedEq m v w := Eq.symm h
theorem maskedEq.trans (h : maskedEq m w v) (k : maskedEq m v u) : maskedEq m w u :=
  Eq.trans h k

theorem maskedEq_iff_bits :
    maskedEq m w v ↔ ∀ i, m.testBit i = true → w.testBit i = v.testBit i := by
  constructor
  · intro h i hi
    have e := congrArg (fun x : Nat => x.testBit i) (show w &&& m = v &&& m from h)
    simpa only [Nat.testBit_and, hi, Bool.and_true] using e
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    cases hi : m.testBit i <;> simp [Nat.testBit_and, hi, h]

theorem maskedEq.mono (h : maskedEq m w v) (sub : Covers n m) : maskedEq n w v :=
  maskedEq_iff_bits.mpr fun i hi => maskedEq_iff_bits.mp h i (sub i hi)

theorem maskedEq.or_left (h : maskedEq m w v) (x : Nat) : maskedEq m (x ||| w) (x ||| v) := by
  apply maskedEq_iff_bits.mpr
  intro i hi
  rw [Nat.testBit_or, Nat.testBit_or, maskedEq_iff_bits.mp h i hi]

/-- A covering mask preserves the whole value. -/
theorem covers_iff : Covers w m ↔ eq (w &&& m) w := by
  constructor
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    cases hi : w.testBit i <;> simp [Nat.testBit_and, hi]
    exact h i hi
  · intro h i hi
    have e := congrArg (fun x : Nat => x.testBit i) (show w &&& m = w from h)
    simpa only [Nat.testBit_and, hi, Bool.true_and] using e

/-- Move the observation back to its original bit positions. -/
theorem mask_shift (w m d : Nat) : eq (w &&& (m <<< d)) (clip w d m <<< d) := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [clip, Nat.testBit_and, Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
  by_cases hi : d ≤ i
  · simp [hi, Nat.add_sub_of_le hi]
  · simp [hi]

theorem clip_iff {d : Nat} : clip w d m = clip v d m ↔ maskedEq (m <<< d) w v := by
  unfold maskedEq
  rw [(mask_shift w m d).toEq, (mask_shift v m d).toEq]
  exact ⟨fun h => congrArg (· <<< d) h, fun h => by
    simpa only [Nat.shiftLeft_shiftRight] using congrArg (· >>> d) h⟩

/-! Big-endian byte cuts. Like drop followed by take, the mask stops at
    the end of the 32-byte word even when the cut extends past it. -/

def bytesCut (w start len : Nat) : List Nat := ((wordBytes w).drop start).take len

def cutMask (start len : Nat) : Nat :=
  mask (8 * min len (32 - start)) <<< (8 * (32 - (start + len)))

theorem bit_cutMask (start len i : Nat) :
    (cutMask start len).testBit i = true ↔
      8 * (32 - (start + len)) ≤ i ∧ i < 8 * (32 - start) := by
  simp only [cutMask, mask, Nat.testBit_shiftLeft, bit_mask, Bool.and_eq_true, decide_eq_true_eq]
  constructor <;> intro h <;> exact ⟨h.1, by omega⟩

/-- No byte cut observes overflow above bit 255. -/
theorem maskedEq.cut_mod (w start len : Nat) : maskedEq (cutMask start len) w (w % W) := by
  apply maskedEq_iff_bits.mpr
  intro i hi
  have := (bit_cutMask start len i).mp hi
  rw [W, Nat.testBit_mod_two_pow, decide_eq_true (show i < 256 by omega), Bool.true_and]

private theorem byte_eq_iff (w v j : Nat) :
    w / 256^(31-j) % 256 = v / 256^(31-j) % 256 ↔
      ∀ k, k < 8 → w.testBit (k + 8*(31-j)) = v.testBit (k + 8*(31-j)) := by
  rw [show 256 = 2^8 by rfl, ← Nat.pow_mul]
  constructor
  · intro h k hk
    have e := congrArg (fun x : Nat => x.testBit k) h
    simpa only [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, decide_eq_true hk,
      Bool.true_and] using e
  · intro h
    apply Nat.eq_of_testBit_eq
    intro k
    simp only [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
    by_cases hk : k < 8 <;> simp [hk, h]

theorem maskedEq_cutMask_iff {start len : Nat} :
    maskedEq (cutMask start len) w v ↔ bytesCut w start len = bytesCut v start len := by
  simp only [maskedEq_iff_bits, bit_cutMask, bytesCut, wordBytes, ← List.map_drop,
    ← List.map_take, List.take_drop, List.take_range]
  simp only [List.range_eq_range', List.drop_range',
    Nat.mul_one, Nat.zero_add, List.map_inj_left, List.mem_range', Nat.one_mul, byte_eq_iff]
  constructor
  · rintro h j ⟨a, ha, rfl⟩ k hk
    exact h _ ⟨by omega, by omega⟩
  · intro h i hi
    -- Bit i belongs to big-endian byte 31 - i / 8, at offset i % 8.
    have e := h (31 - i / 8) ⟨31 - i / 8 - start, by omega, by omega⟩ (i % 8) (by omega)
    rwa [show i % 8 + 8 * (31 - (31 - i / 8)) = i by omega] at e

/-! Existing graph and refinement proofs in terms of word facts. -/

variable {c : Ctx} {r : Option Nat} {val : Nat → Nat} {f i a : Nat}

theorem of_bits (h : Values c r val) (e : bits c f i = some m) :
    eq (val i &&& m) (val i) := covers_iff.mp (bits_ok h f i m e)

theorem of_step {o : Op} {xs : List Nat} (h : Values c r val) (e : Simplify.step c r i o xs = true) :
    eq (val i) (o.eval (xs.map val)) := step_ok h e

theorem of_upper (h : Values c r val) (e : Simplify.upper c f i = some n) :
    upper (val i) n := upper_ok h f i n e

theorem of_congruent (h : Values c r val) (hm : val m ≠ 0)
    (e : Simplify.congruent c m i a = true) :
    congruent (val m) (val a) (val i) := congruent_ok h hm e

theorem lin_iff {cd : Call} {L Li : Kernel.Loops} {env envi : Kernel.Env}
    {g ir : List Kernel.Node} {l : Lin} :
    l.Holds m cd L env g Li envi ir ↔
      congruent m (Kernel.den m cd Li envi ir l.w) (l.form.val m cd L env g) ∧
      upper (Kernel.den m cd Li envi ir l.w) l.bound := Iff.rfl

/-- The sentinel bound W also requires an exact, in-range word. -/
theorem compRel_iff {b : Nat} :
    CompRel m b w v ↔ congruent m w v ∧ upper w b ∧ (b = W → eq w v ∧ w < W) := Iff.rfl

end Adder.Rel
