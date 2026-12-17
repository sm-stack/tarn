import Adder.Swar.Modular

namespace Adder.Swar

def pack4 := pack 64 4
def unpack4 := lane 64
def InRange4 := InRange 64 4
def inRange4 (p : Nat) (x : Pack4x64) := inRange 63 4 p x
@[adder_leaf] def addMod4 (p : Nat) (x y : Pack4x64) : Pack4x64 := addMod 63 4 p x y
def subMod4 (p : Nat) (x y : Pack4x64) : Pack4x64 := subMod 63 4 p x y
def mulScalar4 (s : Nat) (x : Pack4x64) : Pack4x64 := wmul x s
@[adder_leaf] def mulScalarMod4 (p s : Nat) (x : Pack4x64) : Pack4x64 := mulScalarMod 63 4 32 p s x

variable {p x y i s : Nat}

theorem unpack_pack4 {f : Nat → Nat} (h : Bounded 4 (2^64) f) (hi : i < 4) :
    unpack4 (pack4 f) i = f i := Proof.lane_pack h hi

theorem inRange4_iff (hp : p ≤ 2^63) (hx : x < 2^256) :
    inRange4 p x = 1 ↔ InRange4 p x :=
  Proof.range_iff (k := 63) (n := 4) rfl (by decide) hp hx

theorem addMod4_ok (hp : p ≤ 2^62) (hx : x < 2^256) (hy : y < 2^256)
    (a : InRange4 p x) (b : InRange4 p y) (hi : i < 4) :
    unpack4 (addMod4 p x y) i = (unpack4 x i + unpack4 y i) % p :=
  (Proof.modular (k := 63) (n := 4) (p := p) rfl (by decide) (by omega) hx hy a b hi).1

theorem subMod4_ok (hp : p ≤ 2^62) (hx : x < 2^256) (hy : y < 2^256)
    (a : InRange4 p x) (b : InRange4 p y) (hi : i < 4) :
    unpack4 (subMod4 p x y) i = (unpack4 x i + p - unpack4 y i) % p :=
  (Proof.modular (k := 63) (n := 4) (p := p) rfl (by decide) (by omega) hx hy a b hi).2

theorem mulScalar4_ok (hs : s < 2^32) (hx : x < 2^256)
    (a : InRange4 (2^32) x) (hi : i < 4) :
    unpack4 (mulScalar4 s x) i = unpack4 x i * s :=
  (Proof.product (k := 63) (n := 4) (d := 32) rfl rfl (by decide) (Nat.le_refl _)
    (by decide) hs hx a hi).1

theorem mulScalarMod4_ok (hp : p ≤ 2^32) (hs : s < p) (hx : x < 2^256)
    (a : InRange4 p x) (hi : i < 4) :
    unpack4 (mulScalarMod4 p s x) i = unpack4 x i * s % p :=
  (Proof.product (k := 63) (n := 4) (d := 32) rfl rfl (by decide) hp
    (by omega) hs hx a hi).2

def get4 (x : Pack4x64) (i : Nat) := wand (wshr (wmul 64 i) x) (2^64-1)

def set4 (x : Pack4x64) (i v : Nat) : Pack4x64 :=
  wxor x (wshl (wmul 64 i) (wxor (get4 x i) v))

theorem get4_ok (x : Nat) (hi : i < 4) : get4 x i = unpack4 x i := by
  rw [get4, wmul, Nat.mod_eq_of_lt (by omega), wshr, ite_eq_left (by omega)]
  exact and_low _ _

theorem set4_ok {j v : Nat} (hi : i < 4) (hj : j < 4) (hv : v < 2^64) :
    unpack4 (set4 x i v) j = if j = i then v else unpack4 x j := by
  unfold unpack4
  apply Nat.eq_of_testBit_eq
  intro t
  by_cases ht : t < 64
  · rw [Proof.laneBit ht, set4, get4_ok _ hi, wmul, Nat.mod_eq_of_lt (by omega)]
    change (x ^^^ wshl (64*i) (lane 64 x i ^^^ v)).testBit _ = _
    rw [Nat.testBit_xor, Proof.leftBit (by omega) (by omega), Nat.testBit_xor]
    by_cases e : j = i
    · subst j
      rw [ite_eq_left rfl, Nat.add_sub_cancel, Proof.laneBit ht, decide_eq_true (by omega)]
      cases x.testBit (t+64*i) <;> cases v.testBit t <;> rfl
    · rw [ite_eq_right e, Proof.laneBit ht]
      by_cases h : 64*i ≤ t+64*j
      · have hl : 64 ≤ t+64*j-64*i := by omega
        have low : lane 64 x i < 2^(t+64*j-64*i) :=
          Nat.lt_of_lt_of_le (Proof.digits 64 4 x i hi) (Nat.pow_le_pow_right (by decide) hl)
        have val := Nat.lt_of_lt_of_le hv (Nat.pow_le_pow_right (by decide) hl)
        simp [Nat.testBit_lt_two_pow low, Nat.testBit_lt_two_pow val]
      · simp [h]
  · have l : ∀ a k, (lane 64 a k).testBit t = false := fun a k =>
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos 64))
        (Nat.pow_le_pow_right (by decide) (by omega)))
    rw [l]
    split
    · exact (Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hv (Nat.pow_le_pow_right (by decide) (by omega)))).symm
    · rw [l]

/-- Lane semantics of the composed multiply-add used by the vector loop. -/
theorem mulAdd4_ok (hp : p ≤ 2^32) (hs : s < p) (hx : x < 2^256) (hy : y < 2^256)
    (a : InRange4 p x) (b : InRange4 p y) (hi : i < 4) :
    unpack4 (addMod4 p (mulScalarMod4 p s x) y) i =
      (unpack4 x i * s + unpack4 y i) % p := by
  have hw : mulScalarMod4 p s x < 2^256 := Nat.mod_lt _ (Nat.two_pow_pos _)
  have hr : InRange4 p (mulScalarMod4 p s x) := by
    intro j hj
    change unpack4 _ j < p
    rw [mulScalarMod4_ok hp hs hx a hj]
    exact Nat.mod_lt _ (by omega)
  rw [addMod4_ok (by omega) hw hy hr b hi, mulScalarMod4_ok hp hs hx a hi,
    Nat.mod_add_mod]

end Adder.Swar
