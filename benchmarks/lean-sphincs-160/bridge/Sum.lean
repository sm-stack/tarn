module
public import Recovery

@[expose] public section
-- The masks reduce nibble sums to ten 16-bit lanes. The multiplication
-- extracts their total without carry into the next lane.
namespace Bridge

set_option maxHeartbeats 800000

def nibSum : Nat → Nat → Nat
  | 0, _ => 0
  | n+1, x => x % 16 + nibSum n (x/16)

theorem digit_sum (x : Nat) : digitSum x = nibSum 40 (x / 2^96) := by
  have aux (n : Nat) (hn : n ≤ 40) :
      ((List.range n).map (digit x)).sum = nibSum n (x / 2^(256-4*n)) := by
    induction n with
    | zero => simp [nibSum]
    | succ n ih =>
      rw [List.range_succ, List.map_append, List.sum_append, ih (by omega),
        nibSum, Nat.div_div_eq_div_mul, show (16:Nat) = 2^4 by decide, ← pow_add,
        show 256 - 4*(n+1)+4 = 256-4*n by omega]
      simp [digit, Nat.add_comm]
  exact aux 40 (by decide)

def repeated (v : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => v + 65536 * repeated v n

def pairs (n x : Nat) :=
  (x &&& repeated 3855 n) + (x / 16 &&& repeated 3855 n)

def lanes (n x : Nat) :=
  (pairs n x &&& repeated 255 n) + (pairs n x / 256 &&& repeated 255 n)

theorem and_step (x v m : Nat) (hv : v < 65536) :
    (x &&& (v + 65536*m)) = (x % 65536 &&& v) + 65536 * (x/65536 &&& m) := by
  have h := Nat.mod_add_div (x &&& (v + 65536*m)) (2^16)
  rw [Nat.and_mod_two_pow, Nat.and_div_two_pow] at h
  rw [show (2:Nat)^16 = 65536 by decide, show (v+65536*m)%65536 = v by omega,
    show (v+65536*m)/65536 = m by omega] at h
  exact h.symm

theorem mask_pair (x : Nat) :
    (x % 65536 &&& 3855) = x%16 + 256*(x/256%16) := by
  have h := Nat.mod_add_div (x%65536 &&& 3855) (2^8)
  rw [Nat.and_mod_two_pow, Nat.and_div_two_pow,
    show 3855 % 2^8 = 2^4-1 by decide, show 3855 / 2^8 = 2^4-1 by decide,
    Nat.and_two_pow_sub_one_eq_mod, Nat.and_two_pow_sub_one_eq_mod] at h
  omega

theorem lane_step (n x : Nat) :
    lanes (n+1) x = x%16 + x/16%16 + x/256%16 + x/4096%16 +
      65536*lanes n (x/65536) := by
  have pair : pairs (n+1) x = x%16 + x/16%16 +
      256*(x/256%16 + x/4096%16) + 65536*pairs n (x/65536) := by
    unfold pairs
    rw [repeated, and_step (hv := by decide), and_step (hv := by decide), mask_pair, mask_pair,
      show x/16/65536 = x/65536/16 by omega]
    omega
  unfold lanes
  rw [repeated, and_step (hv := by decide), and_step (hv := by decide),
    show 255 = 2^8-1 by decide, Nat.and_two_pow_sub_one_eq_mod, Nat.and_two_pow_sub_one_eq_mod,
    show pairs (n+1) x / 65536 = pairs n (x/65536) by omega,
    show pairs (n+1) x / 256 / 65536 = pairs n (x/65536)/256 by omega]
  have lo : pairs (n+1) x % 65536 = x%16 + x/16%16 +
      256*(x/256%16 + x/4096%16) := by rw [pair, Nat.add_mul_mod_self_left]; omega
  have hi : pairs (n+1) x / 256 % 65536 % 2^8 = x/256%16 + x/4096%16 := by
    rw [Nat.mod_mod_of_dvd _ (by decide : 2^8 ∣ 65536), ← Nat.mod_mul_right_div_self, show 256*2^8 = 65536 by decide, lo]
    omega
  rw [hi, lo]
  omega

theorem lane_bounds (n x : Nat) :
    lanes (n+1) x % 65535 = nibSum (4*(n+1)) x % 65535 ∧
    lanes (n+1) x ≤ nibSum (4*(n+1)) x * 65536^n ∧
    nibSum (4*(n+1)) x ≤ 60*(n+1) := by
  induction n generalizing x with
  | zero =>
    rw [lane_step]
    simp only [show ∀ y, lanes 0 y = 0 by simp [lanes, repeated], nibSum, pow_zero,
      Nat.reduceAdd, Nat.reduceMul, Nat.div_div_eq_div_mul]
    omega
  | succ n ih =>
    specialize ih (x/65536)
    rw [lane_step, Nat.mul_succ 4 (n+1), nibSum, nibSum, nibSum, nibSum,
      show x/16/16/16/16 = x/65536 by omega, show x/16/16/16 = x/4096 by omega,
      show x/16/16 = x/256 by omega, pow_succ, ← Nat.mul_assoc]
    have one : 1 ≤ (65536:Nat)^n := Nat.one_le_pow _ _ (by decide)
    have le := Nat.mul_le_mul_left (x%16 + (x/16%16 + (x/256%16 + x/4096%16))) one
    simp only [Nat.add_mul] at le ⊢
    omega

theorem horizontal (x s : Nat) (hm : x % 65535 = s)
    (hb : x ≤ s * 65536^9) (hs : s ≤ 600) :
    x * repeated 1 10 % 2^256 / 2^144 % 65536 = s := by
  have k := Nat.mod_add_div x 65535
  rw [hm] at k
  have l : repeated 1 10 = 0x0001000100010001000100010001000100010001 := by decide
  rw [show (2:Nat)^256 = 2^144 * 2^112 by decide, Nat.mod_mul_right_div_self,
    Nat.mod_mod_of_dvd _ (by decide : 65536 ∣ 2^112)]
  have eq : x * repeated 1 10 / 2^144 = s + 65536 * (x/65535) := by
    rw [l]
    omega
  rw [eq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]

theorem fast_sum (x : Nat) :
    lanes 10 (x/2^96) * repeated 1 10 % 2^256 / 2^144 % 65536 = digitSum x := by
  rw [digit_sum]
  obtain ⟨hm,hb,hs⟩ := lane_bounds 9 (x/2^96)
  apply horizontal (hb := hb) (hs := hs)
  exact hm.trans (Nat.mod_eq_of_lt (lt_of_le_of_lt hs (by decide)))

end Bridge
