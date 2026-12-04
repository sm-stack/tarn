/-
Multiplication in two extensions of the KoalaBear field, whose order is
2^31 - 2^24 + 1: the quartic one, where x^4 = 3, and the quintic one, where
x^5 = 1 - x^2. An element is its coefficients, lowest first, each an
argument word; `ext4Mul` and `ext5Mul` take the coefficients of two
elements and return those of the product.

These are written as the definition reads: every product of coefficients,
then the sums. Nothing is done for the compiler.
-/
import Adder.Read

open Adder

namespace Algebra

/-- The order of the KoalaBear field. -/
def koala : Nat := 2 ^ 31 - 2 ^ 24 + 1

def kadd (a b : Nat) : Nat := Mod.add koala a b

def kmul (a b : Nat) : Nat := Mod.mul koala a b

def ksub (a b : Nat) : Nat := Mod.add koala a (Mod.neg koala b)

/-- The product of `a0 + a1 x + a2 x^2 + a3 x^3` and the same of `b`, where
    x^4 is 3. -/
def ext4Mul (a0 a1 a2 a3 b0 b1 b2 b3 : Nat) : List Nat :=
  let hi0 := kadd (kadd (kmul a1 b3) (kmul a2 b2)) (kmul a3 b1)
  let hi1 := kadd (kmul a2 b3) (kmul a3 b2)
  let hi2 := kmul a3 b3
  [kadd (kmul a0 b0) (kmul 3 hi0),
   kadd (kadd (kmul a0 b1) (kmul a1 b0)) (kmul 3 hi1),
   kadd (kadd (kadd (kmul a0 b2) (kmul a1 b1)) (kmul a2 b0)) (kmul 3 hi2),
   kadd (kadd (kadd (kmul a0 b3) (kmul a1 b2)) (kmul a2 b1)) (kmul a3 b0)]

/-- The product of two elements of five coefficients, where x^5 is
    1 - x^2: so x^6 is x - x^3, x^7 is x^2 - x^4 and x^8 is x^3 + x^2 - 1. -/
def ext5Mul (a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 : Nat) : List Nat :=
  let d0 := kmul a0 b0
  let d1 := kadd (kmul a0 b1) (kmul a1 b0)
  let d2 := kadd (kadd (kmul a0 b2) (kmul a1 b1)) (kmul a2 b0)
  let d3 := kadd (kadd (kadd (kmul a0 b3) (kmul a1 b2)) (kmul a2 b1)) (kmul a3 b0)
  let d4 := kadd (kadd (kadd (kadd (kmul a0 b4) (kmul a1 b3)) (kmul a2 b2)) (kmul a3 b1)) (kmul a4 b0)
  let d5 := kadd (kadd (kadd (kmul a1 b4) (kmul a2 b3)) (kmul a3 b2)) (kmul a4 b1)
  let d6 := kadd (kadd (kmul a2 b4) (kmul a3 b3)) (kmul a4 b2)
  let d7 := kadd (kmul a3 b4) (kmul a4 b3)
  let d8 := kmul a4 b4
  [ksub (kadd d0 d5) d8,
   kadd d1 d6,
   kadd (kadd (ksub d2 d5) d7) d8,
   kadd (ksub d3 d6) d8,
   ksub d4 d7]

plain_kernel ext4Mul
plain_kernel ext5Mul

end Algebra
