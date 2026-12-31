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

/-- Modular induction for values. Unlike replacing the loop comparison,
    carrying a word is sound even across zero. -/
def Linear (f : Nat → Nat) (a d : Nat) := ∀ i, f i % W = (a + i*d) % W

namespace Linear
variable {f g : Nat → Nat} {a b c d : Nat}

theorem index : Linear id 0 1 := by simp [Linear]

theorem fixed (x : Nat) : Linear (fun _ => x) x 0 := by simp [Linear]

theorem plus (x : Linear f a c) (y : Linear g b d) :
    Linear (fun i => wadd (f i) (g i)) (wadd a b) (wadd c d) := by
  intro i
  change (f i + g i) % W % W = ((a+b)%W + i*((c+d)%W))%W
  rw [Nat.mod_mod,Nat.mod_add_mod,Nat.add_mod (a+b),Nat.mul_mod_mod,← Nat.add_mod, Nat.mul_add]
  rw [Nat.add_mod (f i),x,y,← Nat.add_mod]
  congr 1
  ac_rfl

theorem times (x : Linear f a c) (k : Nat) :
    Linear (fun i => wmul (f i) k) (wmul a k) (wmul c k) := by
  intro i
  change (f i * k) % W % W = (a*k%W + i*(c*k%W))%W
  rw [Nat.mod_mod,Nat.mod_add_mod,Nat.add_mod (a*k),Nat.mul_mod_mod,← Nat.add_mod,Nat.mul_mod (f i),x,← Nat.mul_mod,Nat.add_mul,Nat.mul_assoc]

theorem scale (k : Nat) (x : Linear f a c) :
    Linear (fun i => wmul k (f i)) (wmul a k) (wmul c k) := by
  simpa only [wmul,Nat.mul_comm k] using times x k

private theorem restore (u v : Nat) (h : v < W) : (wsub u v + v)%W = u%W := by
  change ((W + u - v)%W + v)%W = _
  rw [Nat.mod_add_mod,Nat.sub_add_cancel (by omega),Nat.add_mod_left]

private theorem cancel (u v k : Nat) (eq : (u+k)%W = (v+k)%W) : u%W = v%W := by
  rw [Nat.add_mod _ k, Nat.add_mod v k, Nat.mod_add_mod,Nat.mod_add_mod] at eq
  have h := congrArg (fun z => (z + (W-k%W))%W) eq
  have le := Nat.le_of_lt (Nat.mod_lt k (show 0 < W by decide))
  simpa only [Nat.mod_add_mod,Nat.add_assoc,Nat.add_sub_of_le le,Nat.add_mod_right] using h

theorem minus (x : Linear f a c) (y : Linear g b d)
    (small : ∀ i, g i < W) (hb : b < W) (hd : d < W) :
    Linear (fun i => wsub (f i) (g i)) (wsub a b) (wsub c d) := by
  intro i
  apply cancel _ _ (g i)
  rw [restore _ _ (small i),x,Nat.add_mod _ (g i),y,← Nat.add_mod]
  rw [show wsub a b + i*wsub c d + (b+i*d) = wsub a b + b + i*(wsub c d+d) by
    rw [Nat.mul_add]; ac_rfl]
  rw [Nat.add_mod (wsub a b + b),restore _ _ hb,Nat.mul_mod i,restore _ _ hd,← Nat.mul_mod,← Nat.add_mod]

end Linear
end Tarn.Tx.DAG
