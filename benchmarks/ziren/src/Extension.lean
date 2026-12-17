import Params
open Adder.Surface Adder.Surface.View Ziren
open scoped Adder.Surface.WordOps
open Adder (wmod)

namespace E4

@[pure] abbrev prime : Nat := 0x7f000001
@[pure] abbrev bias : Nat := 0x7f0000017f0000017f0000017f000001
@[pure] abbrev wide : Nat := 0xffffffffffffffffffffffffffffffff
@[pure] abbrev high : Nat := 0x80000000800000008000000080000000

-- Each lane of a sum or biased difference is below 2p. Adding 2^31-p
-- therefore cannot overflow a lane. The high bits select subtractions.
@[pure] def flags (x : Nat) := (0x00ffffff00ffffff00ffffff00ffffff + x) &&& high
@[pure] def reduce (x : Nat) := x - (flags x >>> 31) * prime
-- Use the arithmetic directly inside hot loops. The other callers share frames.
@[pure] def add (x y : Nat) := reduce (x + y)
@[pure] def sub (x y : Nat) := reduce (bias + x - y)
@[internal] def plus (x y : Nat) := add x y
@[internal] def minus (x y : Nat) := sub x y

-- KoalaBear[X]/(X^4-3) as a quadratic tower. Even and odd parts have
-- 128-bit lanes, so the component products fit without cross-lane carries.
@[pure] def splitPair (x : Nat) :=
  let t := x ||| (x <<< 64)
  let mask := 0xffffffff000000000000000000000000ffffffff
  (t &&& mask, (t >>> 32) &&& mask)

@[pure] def product (x y : Nat) :=
  let (a,b) := splitPair x
  let (c,d) := splitPair y
  let modulus := 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffd
  let ac := mulmod a c modulus
  let bd := mulmod b d modulus
  -- With B = 2^128, MULMOD folds B² to 3. Even for the sums, the
  -- folded low and high coefficients are below 2^66 and 2^65.
  -- Subtracting ac and bd leaves nonnegative coefficients in both lanes.
  let cross := mulmod (a+b) (c+d) modulus - ac - bd
  -- Multiplication by B rotates the two lanes, folding the high one by 3.
  let even := ac + mulmod bd (1 <<< 128) modulus
  let z0 := wmod (even &&& wide) prime
  let z1 := wmod (cross &&& wide) prime
  let z2 := wmod (even >>> 128) prime
  let z3 := wmod (cross >>> 128) prime
  z0 + (z1 <<< 32) + (z2 <<< 64) + (z3 <<< 96)

@[internal] def mul (x y : Nat) := product x y

-- Give the shared byte reversal a single frame across all field reads.
@[internal] def reverseField (x : Nat) := ByteSwap.reverse128 x

@[pure] def swap (x mask n : Nat) := ((x &&& mask) <<< n) ||| ((x >>> n) &&& mask)

-- Reverse two adjacent extension values with one network of byte swaps.
@[internal] def reversePair (x : Nat) :=
  let a := swap x 0x00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff 8
  let b := swap a 0x0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff 16
  let c := swap b 0x00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff 32
  let d := swap c 0x0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff 64
  (d >>> 128, d &&& wide)

@[pure] def read (cd : Call) (atByte : Nat) := reverseField (cd atByte >>> 128)
end E4

-- Keep an independent set of arithmetic entry points for the array
-- transforms. Their underlying arithmetic is shared with E4.
namespace Fold
open E4
@[internal] def plus (x y : Nat) := E4.add x y
@[internal] def minus (x y : Nat) := E4.sub x y
@[internal] def mul (x y : Nat) := product x y
end Fold
