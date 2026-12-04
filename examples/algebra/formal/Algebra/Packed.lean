/-
The same two products as `Koala.lean`, as sol-whir-p3 computes them
(`KoalaBearExt4._mul_packed` and `KoalaBearExt5._mulPacked`, at commit
b82359ec): an element is one word, its coefficients in lanes of 32 bits
from the top, the lowest first. These are functions of words alone: the
kernel has no modulus to reduce by, and every `%` is a MOD the source
writes.

The quartic takes each coefficient out, multiplies them one pair at a time
and reduces each sum once. The quintic multiplies several coefficients at
once: the even and the odd ones of each element spread 64 bits apart, three
integer products for twenty of the twenty-five, and the lanes of the
results taken out again. Its sums stay below 2^68 where the coefficients
are below the modulus, which nothing here checks: on other words both this
and the Solidity compute the same word, and it is no product.
-/
import Adder.Read

open Adder

namespace Algebra

/-- The product of two packed elements of four coefficients, where x^4 is 3. -/
def packed4Mul (a b : Nat) : Nat :=
  let lane := 0xffffffff
  let m := 0x7f000001
  let a0 := wshr 224 a
  let a1 := wand (wshr 192 a) lane
  let a2 := wand (wshr 160 a) lane
  let a3 := wand (wshr 128 a) lane
  let b0 := wshr 224 b
  let b1 := wand (wshr 192 b) lane
  let b2 := wand (wshr 160 b) lane
  let b3 := wand (wshr 128 b) lane
  let c0 := wadd (wmul a0 b0) (wmul 3 (wadd (wadd (wmul a1 b3) (wmul a2 b2)) (wmul a3 b1)))
  let c1 := wadd (wadd (wmul a0 b1) (wmul a1 b0)) (wmul 3 (wadd (wmul a2 b3) (wmul a3 b2)))
  let c2 := wadd (wadd (wadd (wmul a0 b2) (wmul a1 b1)) (wmul a2 b0)) (wmul 3 (wmul a3 b3))
  let c3 := wadd (wadd (wadd (wmul a0 b3) (wmul a1 b2)) (wmul a2 b1)) (wmul a3 b0)
  wor (wor (wor (wshl 224 (wmod c0 m)) (wshl 192 (wmod c1 m))) (wshl 160 (wmod c2 m))) (wshl 128 (wmod c3 m))

/-- The product of two packed elements of five coefficients, where x^5 is
    1 - x^2. -/
def packed5Mul (a b : Nat) : Nat :=
  let m := 0x7f000001
  let mask := 0xffffffff00000000ffffffff00000000ffffffff
  let lane := 0xffffffffffffffff
  let ae := wand (wshr 96 a) mask
  let ao := wand (wshr 128 a) mask
  let be := wand (wshr 96 b) mask
  let bo := wand (wshr 128 b) mask
  let even := wmul ae be
  let odd := wmul ao bo
  let cross := wadd (wmul ae bo) (wmul ao be)
  let c0 := wmul (wshr 224 a) (wshr 224 b)
  let c1 := wshr 192 cross
  let c2 := wadd (wshr 192 even) (wshr 128 odd)
  let c3 := wand (wshr 128 cross) lane
  let c4 := wadd (wand (wshr 128 even) lane) (wand (wshr 64 odd) lane)
  let c5 := wand (wshr 64 cross) lane
  let c6 := wadd (wand (wshr 64 even) lane) (wand odd lane)
  let c7 := wand cross lane
  let c8 := wand even lane
  let bias := wshl 35 m
  wor
    (wor
      (wor
        (wshl 224 (wmod (wadd (wadd c0 c5) (wsub bias c8)) m))
        (wshl 192 (wmod (wadd c1 c6) m)))
      (wor
        (wshl 160 (wmod (wadd (wadd (wadd c2 (wsub bias c5)) c7) c8) m))
        (wshl 128 (wmod (wadd (wadd c3 (wsub bias c6)) c8) m))))
    (wshl 96 (wmod (wadd c4 (wsub bias c7)) m))

plain_kernel packed4Mul
plain_kernel packed5Mul

end Algebra
