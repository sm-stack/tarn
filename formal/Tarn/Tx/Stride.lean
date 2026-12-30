/- Bounds for induction addresses in calldata and memory. -/
import Tarn.Tx.Bounds

namespace Tarn.Tx.DAG
open Kernel

section
variable {g : Nodes} {cd : TxCall} {e : Kernel.Env} {fs : List Nat}
variable (l : Low g cd e fs) (lt : ∀ i, value g cd e i < W)
include l lt

/-- A nonzero signed literal stride. In reverse order the terminal address
    must also be representable, even though the body never reads it. -/
structure Stride where
  down : Bool
  size : Nat
  deriving Repr, DecidableEq

def Stride.atIndex (s : Stride) (a i : Nat) : Nat :=
  if s.down then a - s.size*i else a + s.size*i

def Stride.fits (s : Stride) (c : Ctx) (fs : List Nat) (a n : Nat) : Bool :=
  let start := bounds c fs 8 a
  let span := s.size * (bounds c fs 8 n).hi
  Nat.blt 0 s.size && Nat.blt s.size W &&
    if s.down then Nat.ble span start.lo else Nat.blt (start.hi + span) W

def Stride.before (s : Stride) (x y : Nat) : Prop := if s.down then y < x else x < y

/-- The pointer comparison can replace the index comparison at the foot
    of the loop. This also covers the zero-trip test at the head. -/
theorem Stride.fits_ok {s : Stride} {a n} (h : s.fits (bare g) fs a n = true) :
    ∀ i ≤ value g cd e n,
      s.atIndex (value g cd e a) i < W ∧
      (s.before (s.atIndex (value g cd e a) i) (s.atIndex (value g cd e a) (value g cd e n)) ↔
        i < value g cd e n) := by
  intro i hi
  have ba := bounds_ok l lt 8 a
  have bn := bounds_ok l lt 8 n
  have size := Nat.mul_le_mul_left s.size bn.2
  have early := Nat.mul_le_mul_left s.size hi
  have small := lt a
  simp only [Stride.fits,Bool.and_eq_true,Nat.blt_eq] at h
  have same : s.size*i < s.size*value g cd e n ↔ i < value g cd e n :=
    ⟨fun hlt => by
      by_cases hle : value g cd e n ≤ i
      · exact False.elim (Nat.not_le_of_lt hlt (Nat.mul_le_mul_left _ hle))
      · omega, fun hlt => by
        have le := Nat.mul_le_mul_left s.size (show i + 1 ≤ value g cd e n from hlt)
        rw [Nat.mul_succ] at le
        omega⟩
  cases d : s.down <;> simp only [d,Stride.atIndex,Stride.before,Bool.false_eq_true,ite_false,ite_true,Nat.ble_eq,Nat.blt_eq] at h ⊢
  · have := Nat.add_le_add ba.2 size
    refine ⟨?_,?_⟩
    · omega
    · rw [← same]
      clear same
      constructor <;> intro <;> omega
  · have := ba.1
    refine ⟨?_,?_⟩
    · omega
    · rw [← same]
      clear same
      constructor <;> intro <;> omega

/-- Advancing a checked pointer agrees with recomputing the address. -/
theorem Stride.step_ok {s : Stride} {a n} (h : s.fits (bare g) fs a n = true)
    {i} (hi : i < value g cd e n) :
    (if s.down then wsub (s.atIndex (value g cd e a) i) s.size
     else wadd (s.atIndex (value g cd e a) i) s.size) = s.atIndex (value g cd e a) (i+1) := by
  have small := (Stride.fits_ok l lt h (i+1) hi).1
  cases d : s.down
  · simp only [d,Stride.atIndex,Bool.false_eq_true,ite_false,wadd,Nat.mul_succ,← Nat.add_assoc] at small ⊢
    exact Nat.mod_eq_of_lt small
  · have ba := (bounds_ok l lt 8 a).1
    have le := Nat.mul_le_mul_left s.size (Nat.le_trans hi (bounds_ok l lt 8 n).2)
    simp only [Stride.fits,d,ite_true,Bool.and_eq_true,Nat.ble_eq] at h
    simp only [d,Stride.atIndex,ite_true,wsub,Nat.mul_succ] at small le ⊢
    rw [show 2^256 + (value g cd e a - s.size*i) - s.size = value g cd e a - (s.size*i+s.size) + 2^256 by omega,
      Nat.add_mod_right]
    exact Nat.mod_eq_of_lt small

end
end Tarn.Tx.DAG
