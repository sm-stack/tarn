/-
What `horner` computes: the value of a polynomial, with every power
written out.

`polyAt coeffs x` is the sum of `coeffs[i] * x ^ i`, a number with no
modulus. `horner_spec` says `horner`, given the coefficients from the
highest power down, is that sum modulo the Stark prime, for any
coefficients and any `x`. Nothing here is about the kernel or the
bytecode.
-/
import Starknet.Columns

open Adder

namespace Starknet

/-- The sum of `coeffs[i] * x ^ (k + i)`. -/
def polyFrom (k : Nat) : List Nat → Nat → Nat
  | [], _ => 0
  | a :: rest, x => a * x ^ k + polyFrom (k + 1) rest x

/-- The value at `x` of the polynomial whose coefficient of `x ^ i` is
    `coeffs[i]`: the sum of `coeffs[i] * x ^ i`. -/
def polyAt (coeffs : List Nat) (x : Nat) : Nat := polyFrom 0 coeffs x

theorem polyFrom_append (x c : Nat) : ∀ (l : List Nat) (k : Nat),
    polyFrom k (l ++ [c]) x = polyFrom k l x + c * x ^ (k + l.length)
  | [], k => by simp [polyFrom]
  | a :: l, k => by
      simp only [List.cons_append, polyFrom, polyFrom_append x c l (k + 1), List.length_cons]
      have : k + 1 + l.length = k + (l.length + 1) := by omega
      rw [this, Nat.add_assoc]

/-- Horner's rule on numbers, from `acc`: each coefficient takes the sum so
    far times `x`. -/
def hornerFrom (x : Nat) (acc : Nat) (coeffs : List Nat) : Nat :=
  coeffs.foldl (fun acc c => c + acc * x) acc

theorem hornerFrom_eq (x : Nat) : ∀ (coeffs : List Nat) (acc : Nat),
    hornerFrom x acc coeffs = acc * x ^ coeffs.length + polyAt coeffs.reverse x
  | [], acc => by simp [hornerFrom, polyAt, polyFrom]
  | c :: rest, acc => by
      have ih := hornerFrom_eq x rest (c + acc * x)
      simp only [hornerFrom, List.foldl_cons] at ih ⊢
      rw [ih, List.reverse_cons]
      simp only [polyAt, polyFrom_append, List.length_reverse, List.length_cons, Nat.zero_add]
      rw [Nat.add_mul, Nat.pow_succ, Nat.mul_assoc acc x, Nat.mul_comm x (x ^ rest.length)]
      omega

/-- The fold of `horner` is Horner's rule on numbers, reduced. -/
theorem fold_mod (x : Nat) : ∀ (coeffs : List Nat) (acc n : Nat), acc = n % stark →
    coeffs.foldl (fun acc c => Mod.add stark c (Mod.mul stark acc x)) acc = hornerFrom x n coeffs % stark
  | [], acc, n, h => by simpa [hornerFrom] using h
  | c :: rest, acc, n, h => by
      simp only [List.foldl_cons, hornerFrom]
      refine fold_mod x rest _ (c + n * x) ?_
      simp only [Mod.add, Mod.mul, h]
      rw [Nat.add_mod_mod, Nat.add_mod c, Nat.mod_mul_mod, ← Nat.add_mod]

/-- `horner` of the coefficients from the highest power down is the value at
    `x` of the polynomial with those coefficients, modulo the Stark prime. -/
theorem horner_spec (coeffs : List Nat) (x : Nat) : horner coeffs x = polyAt coeffs.reverse x % stark := by
  cases coeffs with
  | nil => simp [horner, polyAt, polyFrom]
  | cons c rest =>
    simp only [horner]
    rw [fold_mod x rest (Mod.of stark c) c rfl, hornerFrom_eq, List.reverse_cons]
    simp only [polyAt, polyFrom_append, List.length_reverse, Nat.zero_add]
    rw [Nat.add_comm]

/-- info: 'Starknet.horner_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms horner_spec

end Starknet
