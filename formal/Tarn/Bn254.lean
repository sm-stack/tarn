import Tarn.Plain

/-! Scalar field operations recognized by the expression reader. -/
namespace Tarn

/-- BN254 scalar field order and default modulus for field expressions. -/
def P : Nat := 0x30644e72e131a029b85045b68181585d2833e84879b9709143e1f593f0000001

def fadd (a b : Nat) : Nat := (a + b) % P

def fmul (a b : Nat) : Nat := (a * b) % P

/-- The residue `-a`. -/
def fneg (a : Nat) : Nat := (P - a % P) % P

/-- A word read as a field element: its residue. -/
def felt (a : Nat) : Nat := a % P

/-- `Mod.entry` modulo p: the entry of a table of constants for the turn
    with `r` turns left, `table[r - 1]` as a field element. -/
def entryAt (table : List Nat) (r : Nat) : Nat :=
  match Nat.land r (maskFor table.length) with
  | 0 => 0
  | i + 1 => table.getD i 0 % P

end Tarn
