import Tarn
open Tarn.Surface

section
open scoped Tarn.Surface.WordOps

def bitLength (x : U256) : Nat := 256 - leadingZeros x.val

def bitLengthEntry (x : U256) : Pure Nat := tarn_do
  return 256 - Tarn.wclz x.val

theorem bitLengthEntry_eq (x : U256) (cd : Tarn.Call) :
    bitLengthEntry x cd = .ok (bitLength x) := by
  with_unfolding_all rfl

-- Binary search. Each comparison selects a half and contributes one offset.
def scan1 (x : Nat) := if x = 0 then 0 else 1

def scan2 (x : Nat) :=
  let s := if x < 0x2 then 0 else 1
  s + scan1 (x >>> s)

def scan4 (x : Nat) :=
  let s := if x < 0x4 then 0 else 2
  s + scan2 (x >>> s)

def scan8 (x : Nat) :=
  let s := if x < 0x10 then 0 else 4
  s + scan4 (x >>> s)

def scan16 (x : Nat) :=
  let s := if x < 0x100 then 0 else 8
  s + scan8 (x >>> s)

def scan32 (x : Nat) :=
  let s := if x < 0x10000 then 0 else 16
  s + scan16 (x >>> s)

def scan64 (x : Nat) :=
  let s := if x < 0x100000000 then 0 else 32
  s + scan32 (x >>> s)

def scan128 (x : Nat) :=
  let s := if x < 0x10000000000000000 then 0 else 64
  s + scan64 (x >>> s)

@[internal] def scan256 (x : Nat) :=
  let s := if x < 0x100000000000000000000000000000000 then 0 else 128
  s + scan128 (x >>> s)

def scan256Entry (x : Nat) : Pure Nat := tarn_do
  return scan256 x

end

private def Correct (bits : Nat) (scan : Nat → Nat) :=
  ∀ x, x < 2 ^ bits → scan x = if x = 0 then 0 else x.log2 + 1

private theorem half {k : Nat} {scan : Nat → Nat} (hk : k ≤ 128) (prev : Correct k scan) :
    Correct (k + k) (fun x =>
      let s := if x < 2 ^ k then 0 else k
      Tarn.wadd s (scan (Tarn.wshr s x))) := by
  intro x hx
  have bound : 256 < 2 ^ 256 := by decide
  by_cases h : x < 2 ^ k
  · simp only [ite_eq_left h, Tarn.wshr, Nat.zero_lt_succ, ↓reduceIte, Nat.pow_zero,
      Nat.div_one, prev x h, Tarn.wadd, Nat.zero_add]
    apply Nat.mod_eq_of_lt
    split
    · omega
    · have := (Nat.log2_lt (by assumption : x ≠ 0)).mpr h
      omega
  · have p : 0 < 2 ^ k := Nat.two_pow_pos _
    have nz : x ≠ 0 := by omega
    have pos : 1 ≤ x / 2 ^ k := (Nat.le_div_iff_mul_le p).mpr (by omega)
    have small : x / 2 ^ k < 2 ^ k := (Nat.div_lt_iff_lt_mul p).mpr (by rwa [← Nat.pow_add])
    have log : x.log2 = (x / 2 ^ k).log2 + k := by
      obtain ⟨lo, hi⟩ := (Nat.log2_eq_iff (by omega : x / 2 ^ k ≠ 0)).mp rfl
      apply (Nat.log2_eq_iff nz).mpr
      rw [Nat.pow_add, Nat.add_right_comm _ k 1, Nat.pow_add _ (_ + 1)]
      exact ⟨(Nat.le_div_iff_mul_le p).mp lo, (Nat.div_lt_iff_lt_mul p).mp hi⟩
    simp only [ite_eq_right h, Tarn.wshr, ite_eq_left (by omega : k < 256), prev _ small,
      ite_eq_right (by omega : x / 2 ^ k ≠ 0), ite_eq_right nz, Tarn.wadd]
    have := (Nat.log2_lt nz).mpr hx
    rw [Nat.mod_eq_of_lt (by omega)]
    omega

theorem scan_correct (x : Nat) (hx : x < Tarn.W) :
    scan256 x = if x = 0 then 0 else x.log2 + 1 := by
  have base : Correct 1 scan1 := by
    intro x h
    have : x = 0 ∨ x = 1 := by omega
    rcases this with rfl | rfl <;> decide
  have h2 := half (k := 1) (by decide) base
  have h4 := half (k := 2) (by decide) h2
  have h8 := half (k := 4) (by decide) h4
  have h16 := half (k := 8) (by decide) h8
  have h32 := half (k := 16) (by decide) h16
  have h64 := half (k := 32) (by decide) h32
  have h128 := half (k := 64) (by decide) h64
  exact half (k := 128) (by decide) h128 x hx

theorem same_length (x : Nat) (hx : x < Tarn.W) : bitLength ⟨x, hx⟩ = scan256 x := by
  rw [scan_correct x hx]
  unfold bitLength leadingZeros Tarn.wclz Tarn.clzW Tarn.wsub
  dsimp only
  rw [Nat.mod_eq_of_lt hx]
  by_cases h : x = 0
  · subst x
    decide
  have l := (Nat.log2_lt h).mpr (show x < 2 ^ 256 from hx)
  simp only [ite_eq_right h]
  rw [show 2 ^ 256 + 256 - (255 - x.log2) = 2 ^ 256 + (x.log2 + 1) by omega,
    Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]

/-- info: 'scan_correct' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms scan_correct

/-- info: 'same_length' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms same_length

def lengthOf (x : U256) : Pure U256 :=
  pure (Tarn.Word256.ofNat (Tarn.wsub 256 (Tarn.wclz x.val)))

contract Length [lengthOf "bitLength(uint256)(uint256)"]
