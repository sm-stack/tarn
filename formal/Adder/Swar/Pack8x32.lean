import Adder.Swar.Modular

namespace Adder.Swar

def pack8 := pack 32 8
def unpack8 := lane 32
def InRange8 := InRange 32 8
def inRange8 (p : Nat) (x : Pack8x32) := inRange 31 8 p x
@[adder_leaf] def addMod8 (p : Nat) (x y : Pack8x32) : Pack8x32 := addMod 31 8 p x y
def subMod8 (p : Nat) (x y : Pack8x32) : Pack8x32 := subMod 31 8 p x y
def mulScalar8 (s : Nat) (x : Pack8x32) : Pack8x32 := wmul x s
@[adder_leaf] def mulScalarMod8 (p s : Nat) (x : Pack8x32) : Pack8x32 := mulScalarMod 31 8 16 p s x

variable {p x y i s : Nat}

theorem unpack_pack8 {f : Nat → Nat} (h : Bounded 8 (2^32) f) (hi : i < 8) :
    unpack8 (pack8 f) i = f i := Proof.lane_pack h hi

theorem inRange8_iff (hp : p ≤ 2^31) (hx : x < 2^256) :
    inRange8 p x = 1 ↔ InRange8 p x :=
  Proof.range_iff (k := 31) (n := 8) rfl (by decide) hp hx

theorem addMod8_ok (hp : p ≤ 2^30) (hx : x < 2^256) (hy : y < 2^256)
    (a : InRange8 p x) (b : InRange8 p y) (hi : i < 8) :
    unpack8 (addMod8 p x y) i = (unpack8 x i + unpack8 y i) % p :=
  (Proof.modular (k := 31) (n := 8) (p := p) rfl (by decide) (by omega) hx hy a b hi).1

theorem subMod8_ok (hp : p ≤ 2^30) (hx : x < 2^256) (hy : y < 2^256)
    (a : InRange8 p x) (b : InRange8 p y) (hi : i < 8) :
    unpack8 (subMod8 p x y) i = (unpack8 x i + p - unpack8 y i) % p :=
  (Proof.modular (k := 31) (n := 8) (p := p) rfl (by decide) (by omega) hx hy a b hi).2

theorem mulScalar8_ok (hs : s < 2^16) (hx : x < 2^256)
    (a : InRange8 (2^16) x) (hi : i < 8) :
    unpack8 (mulScalar8 s x) i = unpack8 x i * s :=
  (Proof.product (k := 31) (n := 8) (d := 16) rfl rfl (by decide) (Nat.le_refl _)
    (by decide) hs hx a hi).1

theorem mulScalarMod8_ok (hp : p ≤ 2^16) (hs : s < p) (hx : x < 2^256)
    (a : InRange8 p x) (hi : i < 8) :
    unpack8 (mulScalarMod8 p s x) i = unpack8 x i * s % p :=
  (Proof.product (k := 31) (n := 8) (d := 16) rfl rfl (by decide) hp
    (by omega) hs hx a hi).2

/-- Lane semantics of the composed multiply-add used by the vector loop. -/
theorem mulAdd8_ok (hp : p ≤ 2^16) (hs : s < p) (hx : x < 2^256) (hy : y < 2^256)
    (a : InRange8 p x) (b : InRange8 p y) (hi : i < 8) :
    unpack8 (addMod8 p (mulScalarMod8 p s x) y) i =
      (unpack8 x i * s + unpack8 y i) % p := by
  have hw : mulScalarMod8 p s x < 2^256 := Nat.mod_lt _ (Nat.two_pow_pos _)
  have hr : InRange8 p (mulScalarMod8 p s x) := by
    intro j hj
    change unpack8 _ j < p
    rw [mulScalarMod8_ok hp hs hx a hj]
    exact Nat.mod_lt _ (by omega)
  rw [addMod8_ok (by omega) hw hy hr b hi, mulScalarMod8_ok hp hs hx a hi,
    Nat.mod_add_mod]

end Adder.Swar
