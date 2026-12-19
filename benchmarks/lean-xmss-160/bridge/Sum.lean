import Packing
open Tarn
namespace Bridge
set_option maxHeartbeats 350000

def digit (d i : Nat) := d / 2^(256 - 2*(i+1)) % 4
def total (x : Nat) := ((List.range 80).map (digit x)).sum

def base4Sum : Nat → Nat → Nat
  | 0, _ => 0
  | n+1, x => x % 4 + base4Sum n (x/4)

theorem digit_sum (x : Nat) : total x = base4Sum 80 (x / 2^96) := by
  have aux (n : Nat) (hn : n ≤ 80) :
      ((List.range n).map (digit x)).sum = base4Sum n (x / 2^(256-2*n)) := by
    induction n with
    | zero => simp [base4Sum]
    | succ n ih =>
      rw [List.range_succ, List.map_append, List.sum_append, ih (by omega),
        base4Sum, Nat.div_div_eq_div_mul, show (4:Nat) = 2^2 by decide, ← pow_add,
        show 256 - 2*(n+1)+2 = 256-2*n by omega]
      simp [digit, Nat.add_comm]
  exact aux 80 (by decide)

def repeated (v : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => v + 256 * repeated v n

def pairs (n x : Nat) :=
  (x &&& repeated 51 n) + (x / 4 &&& repeated 51 n)

def lanes (n x : Nat) :=
  (pairs n x &&& repeated 15 n) + (pairs n x / 16 &&& repeated 15 n)

theorem and_step (x v m : Nat) (hv : v < 256) :
    (x &&& (v + 256*m)) = (x % 256 &&& v) + 256 * (x/256 &&& m) := by
  have h := Nat.mod_add_div (x &&& (v + 256*m)) (2^8)
  rw [Nat.and_mod_two_pow, Nat.and_div_two_pow] at h
  rw [show (2:Nat)^8 = 256 by decide, show (v+256*m)%256 = v by omega,
    show (v+256*m)/256 = m by omega] at h
  exact h.symm

theorem mask_pair (x : Nat) :
    (x % 256 &&& 51) = x%4 + 16*(x/16%4) := by
  have h := Nat.mod_add_div (x%256 &&& 51) (2^4)
  rw [Nat.and_mod_two_pow, Nat.and_div_two_pow,
    show 51 % 2^4 = 2^2-1 by decide, show 51 / 2^4 = 2^2-1 by decide,
    Nat.and_two_pow_sub_one_eq_mod, Nat.and_two_pow_sub_one_eq_mod] at h
  omega

theorem lane_step (n x : Nat) :
    lanes (n+1) x = x%4 + x/4%4 + x/16%4 + x/64%4 +
      256*lanes n (x/256) := by
  have pair : pairs (n+1) x = x%4 + x/4%4 +
      16*(x/16%4 + x/64%4) + 256*pairs n (x/256) := by
    unfold pairs
    rw [repeated, and_step (hv := by decide), and_step (hv := by decide), mask_pair, mask_pair,
      show x/4/256 = x/256/4 by omega]
    omega
  unfold lanes
  rw [repeated, and_step (hv := by decide), and_step (hv := by decide),
    show 15 = 2^4-1 by decide, Nat.and_two_pow_sub_one_eq_mod, Nat.and_two_pow_sub_one_eq_mod,
    show pairs (n+1) x / 256 = pairs n (x/256) by omega,
    show pairs (n+1) x / 16 / 256 = pairs n (x/256)/16 by omega]
  have lo : pairs (n+1) x % 256 = x%4 + x/4%4 +
      16*(x/16%4 + x/64%4) := by rw [pair, Nat.add_mul_mod_self_left]; omega
  have hi : pairs (n+1) x / 16 % 256 % 2^4 = x/16%4 + x/64%4 := by
    rw [Nat.mod_mod_of_dvd _ (by decide : 2^4 ∣ 256), ← Nat.mod_mul_right_div_self, show 16*2^4 = 256 by decide, lo]
    omega
  rw [hi, lo]
  omega

theorem lane_bounds (n x : Nat) :
    lanes (n+1) x % 255 = base4Sum (4*(n+1)) x % 255 ∧
    lanes (n+1) x ≤ base4Sum (4*(n+1)) x * 256^n ∧
    base4Sum (4*(n+1)) x ≤ 12*(n+1) := by
  induction n generalizing x with
  | zero =>
    rw [lane_step]
    simp only [show ∀ y, lanes 0 y = 0 by simp [lanes, repeated], base4Sum, pow_zero,
      Nat.reduceAdd, Nat.reduceMul, Nat.div_div_eq_div_mul]
    omega
  | succ n ih =>
    specialize ih (x/256)
    rw [lane_step, Nat.mul_succ 4 (n+1), base4Sum, base4Sum, base4Sum, base4Sum,
      show x/4/4/4/4 = x/256 by omega, show x/4/4/4 = x/64 by omega,
      show x/4/4 = x/16 by omega, pow_succ, ← Nat.mul_assoc]
    have one : 1 ≤ (256:Nat)^n := Nat.one_le_pow _ _ (by decide)
    have le := Nat.mul_le_mul_left (x%4 + (x/4%4 + (x/16%4 + x/64%4))) one
    simp only [Nat.add_mul] at le ⊢
    omega

theorem horizontal (x s : Nat) (hm : x % 255 = s)
    (hb : x ≤ s * 256^19) (hs : s ≤ 240) :
    x * repeated 1 20 % 2^256 / 2^152 % 256 = s := by
  have k := Nat.mod_add_div x 255
  rw [hm] at k
  have l : repeated 1 20 = 0x0101010101010101010101010101010101010101 := by decide
  rw [show (2:Nat)^256 = 2^152 * 2^104 by decide, Nat.mod_mul_right_div_self,
    Nat.mod_mod_of_dvd _ (by decide : 256 ∣ 2^104)]
  have eq : x * repeated 1 20 / 2^152 = s + 256 * (x/255) := by
    rw [l]
    omega
  rw [eq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]

theorem fast_sum (x : Nat) :
    lanes 20 (x/2^96) * repeated 1 20 % 2^256 / 2^152 % 256 = total x := by
  rw [digit_sum]
  obtain ⟨hm,hb,hs⟩ := lane_bounds 19 (x/2^96)
  apply horizontal (hb := hb) (hs := hs)
  exact hm.trans (Nat.mod_eq_of_lt (lt_of_le_of_lt hs (by decide)))

theorem digitSum_eq (x : Nat) : digitSum x = total x := by
  let m := 0x3333333333333333333333333333333333333333
  let n := 0x0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
  have step (y : Nat) : wadd (wand y m) (wand (wshr 2 y) m) = pairs 20 y := by
    have h (a : Nat) : wand a m < 2^160 := Nat.and_lt_two_pow a (y := m) (by decide)
    rw [wadd, Nat.mod_eq_of_lt (by have := h y; have := h (wshr 2 y); omega),
      pairs, show repeated 51 20 = m by decide]
    rfl
  have step' (y : Nat) : wadd (wand (pairs 20 y) n)
      (wand (wshr 4 (pairs 20 y)) n) = lanes 20 y := by
    have h (a : Nat) : wand a n < 2^160 := Nat.and_lt_two_pow a (y := n) (by decide)
    rw [wadd, Nat.mod_eq_of_lt (by have := h (pairs 20 y); have := h (wshr 4 (pairs 20 y)); omega),
      lanes, show repeated 15 20 = n by decide]
    rfl
  dsimp only [m,n] at step step'
  simp only [digitSum, opAdd, opAnd, opShr, opMul, step, step']
  rw [show 255 = 2^8-1 by decide, mask, ← fast_sum,
    show repeated 1 20 = 0x0101010101010101010101010101010101010101 by decide]
  simp only [wmul, wshr, show 96 < 256 by decide, show 152 < 256 by decide, ite_true]
  rfl

end Bridge
