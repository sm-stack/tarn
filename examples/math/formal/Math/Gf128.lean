/-
Multiplication in the binary field of 2^128 elements as leanVM writes it
(leanEthereum/leanVM at commit 93a082ff, `field/gf2_64x2.rs`): the field
`K` of 2^64 elements is the polynomials over GF(2) modulo
x^64 + x^4 + x^3 + x + 1, a bit for a coefficient, and an element here is
`c0 + c1 y` over `K` where y^2 = x y + 1. It is the low 128 bits of a word:
`c0` the low 64, `c1` the next 64. Whatever a word holds above them is
ignored.

A product is three polynomials over GF(2), `e0 = c0 d0`,
`e1 = c0 d1 + c1 d0` and `e2 = c1 d1`, products without carries of at most
127 bits each; then y^2 folded away, which leaves `e0 + e2` and
`e1 + x e2`; then each reduced to 64 bits. The EVM has no product without
carries, and the two functions differ in how they make one.

`gf128MulBits` is the plain way: one bit of an operand at a time, the other
operand shifted there and added. Both halves of the other operand ride in
one word, 128 bits apart, so 128 steps make the four products.

`gf128Mul` uses the EVM's integer product. Keep of each operand only the
bits at positions that leave the same remainder by 5: the integer product
of two such words has, at each position of one remainder, the number of
pairs of bits that meet there, and no carry reaches the next such position
while fewer than 32 pairs meet. The lowest bit of that count is the bit of
the product without carries. Twenty-five integer products, one for each
pair of remainders, make one product without carries of two whole words.
With the halves of each operand 128 bits apart, one such product modulo
2^256 is `e0` below and `e1` above (at most 26 pairs meet), and one more
of the upper halves is `e2`.
-/
import Adder.Read

open Adder

namespace Math

/-- The low 64 bits of a word. -/
def low64 : Nat := 2 ^ 64 - 1

/-- The low 64 bits of each half of a word. -/
def halves64 : Nat := low64 + low64 * 2 ^ 128

/-- The two coefficients of an element 128 bits apart: `c0` at bit 0 and
    `c1` at bit 128. -/
def apart (a : Nat) : Nat := wor (wand a low64) (wshl 128 (wand (wshr 64 a) low64))

/-- The two halves of `t`, each of up to 128 bits, reduced modulo
    x^64 + x^4 + x^3 + x + 1 and put side by side as an element. What the
    upper 64 bits of a half come to is added below, and what that pushes
    past bit 63, at most four bits, once more. -/
def reduceBoth (t : Nat) : Nat :=
  let lo := wand t halves64
  let hi := wand (wshr 64 t) halves64
  let spill := wand (wxor (wxor (wshr 63 hi) (wshr 61 hi)) (wshr 60 hi)) halves64
  let v := wxor hi spill
  let r := wand (wxor (wxor (wxor (wxor lo v) (wshl 1 v)) (wshl 3 v)) (wshl 4 v)) halves64
  wor (wand r low64) (wshr 64 r)

/-- From `p`, which holds `e0` below and `c0 d1` above, and `q`, which holds
    `c1 d0` below and `e2` above: `e0 + e2` below and `e1 + x e2` above. -/
def folded (p q : Nat) : Nat :=
  let e2 := wshr 128 q
  wxor (wxor (wxor p (wshl 128 q)) e2) (wshl 129 e2)

/-- The product without carries of the low 64 bits of `x` and all of `y`,
    a bit of `x` at a time. -/
def clmulBits (x y : Nat) : Nat :=
  (List.range 64).foldl (fun acc i => wxor acc (wmul (wand (wshr i x) 1) (wshl i y))) 0

/-- The product, a bit at a time. -/
def gf128MulBits (a b : Nat) : Nat :=
  let y := apart b
  reduceBoth (folded (clmulBits a y) (clmulBits (wshr 64 a) y))

/-- A bit at every fifth position, from bit `k`. -/
def every5 (k : Nat) : Nat := (2 ^ 260 - 1) / 31 * 2 ^ k % 2 ^ 256

/-- The product without carries of two words, modulo 2^256, by twenty-five
    integer products; right while fewer than 32 pairs of bits of one pair of
    remainders meet at a position. -/
def clmul5 (x y : Nat) : Nat :=
  let x0 := wand x (every5 0)
  let x1 := wand x (every5 1)
  let x2 := wand x (every5 2)
  let x3 := wand x (every5 3)
  let x4 := wand x (every5 4)
  let y0 := wand y (every5 0)
  let y1 := wand y (every5 1)
  let y2 := wand y (every5 2)
  let y3 := wand y (every5 3)
  let y4 := wand y (every5 4)
  let z0 := wxor (wxor (wxor (wxor (wmul x0 y0) (wmul x1 y4)) (wmul x2 y3)) (wmul x3 y2)) (wmul x4 y1)
  let z1 := wxor (wxor (wxor (wxor (wmul x0 y1) (wmul x1 y0)) (wmul x2 y4)) (wmul x3 y3)) (wmul x4 y2)
  let z2 := wxor (wxor (wxor (wxor (wmul x0 y2) (wmul x1 y1)) (wmul x2 y0)) (wmul x3 y4)) (wmul x4 y3)
  let z3 := wxor (wxor (wxor (wxor (wmul x0 y3) (wmul x1 y2)) (wmul x2 y1)) (wmul x3 y0)) (wmul x4 y4)
  let z4 := wxor (wxor (wxor (wxor (wmul x0 y4) (wmul x1 y3)) (wmul x2 y2)) (wmul x3 y1)) (wmul x4 y0)
  wor (wor (wor (wor (wand z0 (every5 0)) (wand z1 (every5 1))) (wand z2 (every5 2))) (wand z3 (every5 3)))
    (wand z4 (every5 4))

/-- The product, by integer products. -/
def gf128Mul (a b : Nat) : Nat :=
  let x := apart a
  let y := apart b
  let e2 := clmul5 (wshr 128 x) (wshr 128 y)
  reduceBoth (wxor (wxor (clmul5 x y) e2) (wshl 129 e2))

plain_kernel gf128MulBits
plain_kernel gf128Mul

end Math
