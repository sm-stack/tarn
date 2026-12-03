/-
Arithmetic modulo another number than the default: `goldRound(a, b, c)` is
one round of a permutation over the Goldilocks prime, 2^64 - 2^32 + 1. Each
element gets a constant and is raised to the seventh power, the power
Poseidon takes over this prime; then each is added to the sum of the three,
and the last is negated.

The function is written with `Mod.add`, `Mod.mul` and `Mod.neg` of
`Plain.lean`, which name their modulus, and read as a kernel by
`plain_kernel`. The kernel's modulus is the one the function names: a kernel
has one, and nothing asks that it be prime.
-/
import Adder.Read

open Adder

namespace Algebra

/-- The Goldilocks prime. -/
def gold : Nat := 0xffffffff00000001

/-- `x ^ 7` modulo `gold`. -/
def seventh (x : Nat) : Nat :=
  let x2 := Mod.mul gold x x
  let x4 := Mod.mul gold x2 x2
  Mod.mul gold (Mod.mul gold x4 x2) x

def goldRound (a b c : Nat) : List Nat :=
  let a := seventh (Mod.add gold a 0xb585f766f2144405)
  let b := seventh (Mod.add gold b 0x7746a55f43921ad7)
  let c := seventh (Mod.add gold c 0xb2fb0d31cee799b4)
  let s := Mod.add gold (Mod.add gold a b) c
  [Mod.add gold s a, Mod.add gold s b, Mod.neg gold (Mod.add gold s c)]

plain_kernel goldRound

end Algebra
