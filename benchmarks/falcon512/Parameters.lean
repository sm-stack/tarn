/- Check every packed ROM entry against a primitive root. This does not
   connect the loop implementation to a polynomial specification. -/
import Export

namespace Parameters
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

def reverseBits : Nat → Nat → Nat → Nat
  | 0, _, r => r
  | n+1, x, r => reverseBits n (x/2) (2*r + x%2)

def z (i : Nat) := 49 ^ reverseBits 9 i 0 % 12289

-- Stage m uses i in [m, 2m). Reflect to 3m-1-i for the inverse.
def mirrors (s : Nat) : Bool :=
  let m := 2^s
  (List.range m).all fun g => z (m+g) * z (2*m-1-g) % 12289 == 12288

theorem constants :
    Tarn.Swar.Falcon = 12289 ∧ 49^512 % 12289 = 12288 ∧
    49^1024 % 12289 = 1 ∧ 512 * 12265 % 12289 = 1 ∧
    (List.range 9).all mirrors = true ∧
    pairs.toList = (List.range 128).map (fun i =>
      z i + 2^16 * z (2*i) + 2^32 * z (2*i+1)) ∧
    lastStage.toList = (List.range 256).map (fun i =>
      z (256+i) + 2^16 * z (511-i)) := by
  decide +kernel

/-- info: 'Parameters.constants' does not depend on any axioms -/
#guard_msgs in
#print axioms constants

-- A scalar specification, indexed by binary paths of length k. The
-- first bit selects a half. The root starts at heap index 1.
inductive Path : Nat → Type where
  | endPath : Path 0
  | bit {k} : Bool → Path k → Path (k+1)

abbrev Coeff (k : Nat) := Path k → Int

def forward : (k : Nat) → Nat → Coeff k → Coeff k
  | 0, _, v => fun i => v i % 12289
  | k+1, t, v => fun
    | .bit false i => forward k (2*t) (fun j =>
        v (.bit false j) + z t * v (.bit true j)) i
    | .bit true i => forward k (2*t+1) (fun j =>
        v (.bit false j) - z t * v (.bit true j)) i

-- Inverse roots are minus the roots at reflected indices. Reflecting
-- exchanges the two children at every level. Defer scaling to the end.
def backward : (k : Nat) → Nat → Coeff k → Coeff k
  | 0, _, v => v
  | k+1, r, v => fun
    | .bit b i =>
      let x := backward k (2*r+1) (fun j => v (.bit false j)) i
      let y := backward k (2*r) (fun j => v (.bit true j)) i
      if b then (-(z r : Int) * (x-y)) % 12289 else (x+y) % 12289

def reciprocal : Nat → Nat → Nat → Bool
  | 0, _, _ => true
  | k+1, t, r =>
      decide ((-(z r : Int) * z t) % 12289 = 1) &&
      reciprocal k (2*t) (2*r+1) && reciprocal k (2*t+1) (2*r)

private theorem cancel (a b d x y : Int) (h : a * b % 12289 = 1) :
    a * ((d * (x+b*y)) % 12289 - (d * (x-b*y)) % 12289) % 12289 =
    d*2*y % 12289 := by
  rw [Int.mul_emod, ← Int.sub_emod, ← Int.mul_emod, ← Int.mul_sub,
      show x+b*y-(x-b*y) = 2*(b*y) by omega,
      show a*(d*(2*(b*y))) = a*b*(d*2*y) by ac_rfl,
      Int.mul_emod, h, Int.one_mul, Int.emod_emod]

private theorem roundTrip (k t r : Nat) (v : Coeff k) (i : Path k)
    (ok : reciprocal k t r = true) :
    backward k r (forward k t v) i = 2^k * v i % 12289 := by
  induction k generalizing t r with
  | zero => simp [forward, backward]
  | succ k ih =>
    simp only [reciprocal, Bool.and_eq_true, decide_eq_true_eq] at ok
    cases i with
    | bit b i =>
      rw [backward]
      simp only [forward, ih _ _ _ _ ok.1.2, ih _ _ _ _ ok.2, Int.pow_succ]
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte, ← Int.add_emod, ← Int.mul_add]
        rw [Int.mul_assoc]
        congr 2
        omega
      · exact cancel _ _ _ _ _ ok.1.1

def inverse (v : Coeff 9) (i : Path 9) := 12265 * backward 9 1 v i % 12289

theorem inversion (v : Coeff 9) (i : Path 9) :
    inverse (forward 9 1 v) i = v i % 12289 := by
  have ok : reciprocal 9 1 1 = true := by decide +kernel
  unfold inverse
  rw [roundTrip 9 1 1 v i ok, Int.mul_emod, Int.emod_emod, ← Int.mul_emod,
      ← Int.mul_assoc, Int.mul_emod, show (12265 * 2^9 : Int) % 12289 = 1 by decide,
      Int.one_mul, Int.emod_emod]

/-- info: 'Parameters.inversion' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms inversion
end Parameters
