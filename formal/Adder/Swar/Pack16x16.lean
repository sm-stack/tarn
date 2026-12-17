import Adder.Swar.Pack8x32

namespace Adder.Swar

def pack16 := pack 16 16
def unpack16 := lane 16
@[adder_leaf] def inRange16 (p : Nat) (x : Pack16x16) := inRange 15 16 p x

/-- Deinterleave even and odd lanes, respectively, zero extending each. -/
def widen (x : Pack16x16) : Pack8x32 × Pack8x32 :=
  (wand x (halfMask 16), wand (wshr 16 x) (halfMask 16))

/-- Interleave low halfwords, truncating both arguments. -/
def narrow (a b : Pack8x32) : Pack16x16 :=
  wor (wand a (halfMask 16)) (wshl 16 (wand b (halfMask 16)))

/-- Wrapping addition even for full-width inputs. -/
def add16 (x y : Pack16x16) : Pack16x16 :=
  let a := widen x
  let b := widen y
  narrow (wadd a.1 b.1) (wadd a.2 b.2)

variable {x y i : Nat}

theorem unpack_pack16 {f : Nat → Nat} (h : Bounded 16 (2^16) f) (hi : i < 16) :
    unpack16 (pack16 f) i = f i := Proof.lane_pack h hi

theorem inRange16_iff {p : Nat} (hp : p ≤ 2^15) (hx : x < 2^256) :
    inRange16 p x = 1 ↔ InRange 16 16 p x :=
  Proof.range_iff (k := 15) (n := 16) rfl (by decide) hp hx

open Proof

theorem mask16_ok (a : Nat) (hi : i < 8) :
    unpack8 (wand a (halfMask 16)) i = a / 2^(32*i) % 2^16 := by
  have hm : lane 32 (halfMask 16) i = 2^16-1 := by
    change lane 32 (broadcast 32 8 (2^16-1)) i = _
    rw [splat (by decide : 32*8 = 256) (by decide)]
    exact lane_pack (fun _ _ => by decide) hi
  change (a &&& halfMask 16) / 2^(32*i) % 2^32 = _
  rw [Nat.and_div_two_pow, Nat.and_mod_two_pow, show halfMask 16 / 2^(32*i) % 2^32 = _ from hm,
    and_low, Nat.mod_mod_of_dvd _ (by decide : 2^16 ∣ 2^32)]

theorem widen_ok (x : Nat) (hi : i < 8) :
    unpack8 (widen x).1 i = unpack16 x (2*i) ∧
    unpack8 (widen x).2 i = unpack16 x (2*i+1) := by
  simp only [widen, mask16_ok _ hi, unpack16, lane, wshr, ite_eq_left (by decide : 16 < 256),
    Nat.div_div_eq_div_mul, ← Nat.pow_add, show 16*(2*i) = 32*i by omega,
    show 16*(2*i+1) = 16+32*i by omega, and_self]

theorem narrow_ok (a b : Nat) (hi : i < 16) :
    unpack16 (narrow a b) i = unpack8 (if i%2 = 0 then a else b) (i/2) % 2^16 := by
  have mask : ∀ j : Fin 256, (halfMask 16).testBit j.val = decide (j.val%32 < 16) := by
    decide +kernel
  have m (j) (hj : j < 256) : (halfMask 16).testBit j = decide (j%32 < 16) := mask ⟨j,hj⟩
  apply Nat.eq_of_testBit_eq
  intro t
  rw [Nat.testBit_mod_two_pow]
  by_cases ht : t < 16
  · rw [unpack16, laneBit ht, unpack8, laneBit (by omega : t < 32)]
    change ((a &&& halfMask 16) ||| wshl 16 (b &&& halfMask 16)).testBit _ = _
    rw [Nat.testBit_or, leftBit (by decide) (by omega), Nat.testBit_and, Nat.testBit_and,
      m _ (by omega), m _ (by omega)]
    by_cases e : i%2 = 0
    · have l : (t+16*i)%32 < 16 := by omega
      have r : 16 ≤ t+16*i → ¬ (t+16*i-16)%32 < 16 := by omega
      by_cases h : 16 ≤ t+16*i
      · simp [ht, e, l, r h, show 32*(i/2) = 16*i by omega]
      · simp [ht, e, l, h, show 32*(i/2) = 16*i by omega]
    · simp [ht, e, show ¬ (t+16*i)%32 < 16 by omega, show 16 ≤ t+16*i by omega,
        Nat.mod_eq_of_lt (by omega : t < 32), show t+16*i-16 = t+32*(i/2) by omega]
  · rw [unpack16, Nat.testBit_lt_two_pow (i := t) (Nat.lt_of_lt_of_le (digits 16 16 _ i hi)
      (Nat.pow_le_pow_right (by decide) (by omega)))]
    simp [ht]

theorem narrow_widen (hx : x < 2^256) : narrow (widen x).1 (widen x).2 = x := by
  have hy : narrow (widen x).1 (widen x).2 < 2^256 := by
    apply Nat.or_lt_two_pow
    · exact Nat.lt_of_le_of_lt Nat.and_le_left (Nat.lt_of_le_of_lt Nat.and_le_left hx)
    · exact Nat.mod_lt _ (Nat.two_pow_pos 256)
  apply Proof.ext (by decide : 16*16 = 256) hy hx
  intro j hj
  have w := widen_ok x (by omega : j/2 < 8)
  change unpack16 _ j = _
  rw [narrow_ok _ _ hj]
  split
  · rw [w.1, show 2*(j/2) = j by omega]
    exact Nat.mod_eq_of_lt (digits 16 16 x j hj)
  · rw [w.2, show 2*(j/2)+1 = j by omega]
    exact Nat.mod_eq_of_lt (digits 16 16 x j hj)

theorem add16_ok (hx : x < 2^256) (hy : y < 2^256) (hi : i < 16) :
    unpack16 (add16 x y) i = (unpack16 x i + unpack16 y i) % 2^16 := by
  have part (a b : Nat) (ha : a < 2^256) (hb : b < 2^256)
      (ra : InRange8 (2^16) a) (rb : InRange8 (2^16) b) :
      unpack8 (wadd a b) (i/2) = unpack8 a (i/2) + unpack8 b (i/2) := by
    have h : Bounded 8 (2^32) (fun j => lane 32 a j + lane 32 b j) := by
      intro j hj
      have := ra j hj
      have := rb j hj
      dsimp only
      omega
    have e := add (by decide : 32*8 = 256) h
    rw [ofWord rfl ha, ofWord rfl hb] at e
    rw [e]
    exact lane_pack h (by omega)
  have bounds (z : Nat) (hz : z < 2^256) :
      (widen z).1 < 2^256 ∧ (widen z).2 < 2^256 ∧
      InRange8 (2^16) (widen z).1 ∧ InRange8 (2^16) (widen z).2 := by
    refine ⟨Nat.lt_of_le_of_lt Nat.and_le_left hz,
      Nat.lt_of_le_of_lt Nat.and_le_left (Nat.lt_of_le_of_lt (Nat.div_le_self ..) hz), ?_, ?_⟩
    · intro j hj
      change unpack8 _ j < _
      rw [(widen_ok z hj).1]
      exact digits 16 16 z _ (by omega)
    · intro j hj
      change unpack8 _ j < _
      rw [(widen_ok z hj).2]
      exact digits 16 16 z _ (by omega)
  obtain ⟨xa,xb,xc,xd⟩ := bounds x hx
  obtain ⟨ya,yb,yc,yd⟩ := bounds y hy
  have wx := widen_ok x (by omega : i/2 < 8)
  have wy := widen_ok y (by omega : i/2 < 8)
  dsimp only [add16]
  rw [narrow_ok _ _ hi]
  split
  · rw [part _ _ xa ya xc yc, wx.1, wy.1, show 2*(i/2) = i by omega]
  · rw [part _ _ xb yb xd yd, wx.2, wy.2, show 2*(i/2)+1 = i by omega]

end Adder.Swar
