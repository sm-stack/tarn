/- A Lucas certificate for the modulus. The only prime divisors of p - 1
   are 2 and 7, so three modular exponentiations suffice. -/
module
public import Mathlib.NumberTheory.LucasPrimality
public import Mathlib.Tactic.Ring

public section
namespace AirBridge

private def squares (p : ℕ) : ℕ → ℕ → ℕ
  | 0, a => a
  | k+1, a => squares p k (a*a % p)

private theorem cast_squares (p k a : ℕ) :
    (squares p k a : ZMod p) = (a : ZMod p) ^ (2^k : ℕ) := by
  induction k generalizing a with
  | zero => simp [squares]
  | succ k ih =>
    rw [squares, ih, ZMod.natCast_mod, Nat.cast_mul, pow_succ', pow_mul, sq]

set_option maxRecDepth 4000 in
theorem prime : Nat.Prime 0x7000000000000000000000000000001 := by
  let p := 0x7000000000000000000000000000001
  change p.Prime
  have cert (a k : ℕ) : ((3 : ℕ) : ZMod p) ^ (a*2^k) = 1 ↔ squares p k (3^a) % p = 1 := by
    have : Fact (1 < p) := ⟨by decide⟩
    rw [pow_mul, ← Nat.cast_pow, ← cast_squares, ← (ZMod.val_injective p).eq_iff,
      ZMod.val_natCast, ZMod.val_one]
  apply lucas_primality p (3 : ℕ)
  · rw [show p - 1 = 7 * 2^120 by decide, cert]
    decide +kernel
  intro q hq hd
  rw [show p - 1 = 7 * 2^120 by decide] at hd
  rcases hq.dvd_mul.mp hd with h | h
  · have := (Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 7)).mp h
    subst q
    rw [ne_eq, show (p-1)/7 = 1*2^120 by decide, cert]
    decide +kernel
  · have := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow h)
    subst q
    rw [ne_eq, show (p-1)/2 = 7*2^119 by decide, cert]
    decide +kernel

end AirBridge
