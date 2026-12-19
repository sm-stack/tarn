/- Justify the unwrapped field expressions under explicit word bounds. -/
import Fold
import Prime

open Airbender
namespace AirBridge

instance : Fact p.Prime := ⟨prime⟩
abbrev F := ZMod p

theorem reduce_eq (x : ℕ) : (reduce x : F) = x :=
  ZMod.natCast_mod x p

theorem mul_eq (x y : ℕ) : (mul x y : F) = (x : F) * y := by
  change ((x * y % p : ℕ) : F) = _
  rw [ZMod.natCast_mod, Nat.cast_mul]

theorem mul_lt (x y : ℕ) : mul x y < p := Nat.mod_lt _ (by decide)

private theorem add_exact {a b : ℕ} (h : a + b < 2^256) : Tarn.wadd a b = a+b :=
  Nat.mod_eq_of_lt h

private theorem sub_exact {a b : ℕ} (h : b ≤ a) (ha : a < 2^256) :
    Tarn.wsub a b = a-b := by
  rw [Tarn.wsub, Nat.add_sub_assoc h, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]

theorem interpolate_eq (x a b : ℕ) (ha : a < p) (hb : b < p) :
    (interpolate x a b : F) = (1-(x : F))*a + (x : F)*b := by
  change (reduce (Tarn.wadd a (mul x (Tarn.wsub (Tarn.wadd p b) a))) : F) = _
  have := mul_lt x (p+b-a)
  have hp : p = 0x7000000000000000000000000000001 := rfl
  rw [add_exact (by omega : p+b < 2^256), sub_exact (by omega) (by omega),
    add_exact (by omega), reduce_eq, Nat.cast_add, mul_eq, Nat.cast_sub (by omega),
    Nat.cast_add, ZMod.natCast_self]
  ring

theorem eqFactor_eq (a z : ℕ) (ha : a < p) :
    (eqFactor a z : F) = (a : F)*z + (1-(a : F))*(1-(z : F)) := by
  change (reduce (Tarn.wadd (Tarn.wsub (Tarn.wadd p 1) a)
    (mul (Tarn.wsub (Tarn.wadd p (Tarn.wmul 2 a)) 1) z)) : F) = _
  have := mul_lt (p+2*a-1) z
  have hp : p = 0x7000000000000000000000000000001 := rfl
  rw [Tarn.wmul, Nat.mod_eq_of_lt (by omega), add_exact (by decide : p+1 < 2^256),
    add_exact (by omega : p+2*a < 2^256), sub_exact (by omega) (by omega),
    sub_exact (by omega) (by omega), add_exact (by omega), reduce_eq, Nat.cast_add,
    Nat.cast_sub (by omega), mul_eq, Nat.cast_sub (by omega), Nat.cast_add,
    Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, Nat.cast_one, Nat.cast_ofNat]
  ring

theorem constant_eq (v z b c : ℕ) (hv : v < p) (hb : b < p) (hc : c < p) :
    (roundConstant v z b c : F) = (v : F) - z * ((b : F) + c) ∧
    roundConstant v z b c < 2*p := by
  change ((Tarn.wsub (Tarn.wadd p v) (mul z (Tarn.wadd b c)) : F) = _) ∧
    Tarn.wsub (Tarn.wadd p v) (mul z (Tarn.wadd b c)) < _
  have := mul_lt z (b+c)
  have hp : p = 0x7000000000000000000000000000001 := rfl
  rw [add_exact (by omega : p+v < 2^256), add_exact (by omega : b+c < 2^256),
    sub_exact (by omega) (by omega), Nat.cast_sub (by omega), Nat.cast_add,
    ZMod.natCast_self, zero_add, mul_eq, Nat.cast_add]
  exact ⟨rfl, by omega⟩

theorem eval_eq (r a b c : ℕ) (ha : a < 2*p) (hb : b < p) :
    (roundEval r a b c : F) = (a : F) + r * ((b : F) + r * (c : F)) := by
  change (reduce (Tarn.wadd a (mul r (Tarn.wadd b (mul r c)))) : F) = _
  have := mul_lt r c
  have := mul_lt r (b + mul r c)
  have hp : p = 0x7000000000000000000000000000001 := rfl
  rw [add_exact (by omega : b + mul r c < 2^256), add_exact (by omega),
    reduce_eq, Nat.cast_add, mul_eq, Nat.cast_add, mul_eq]

end AirBridge
