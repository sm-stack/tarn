import Adder.Prelude
open Adder Adder.Prelude

namespace E4

def prime : Word := 0x7f000001
def bias : Word := 0x7f0000017f0000017f0000017f000001
def wide : Word := 0xffffffffffffffffffffffffffffffff
def high : Word := 0x80000000800000008000000080000000

-- Each lane of a sum or biased difference is below 2p. Adding 2^31-p
-- therefore cannot overflow a lane. The high bits select subtractions.
def flags (x : Word) := (0x00ffffff00ffffff00ffffff00ffffff + x) &&& high
def reduce (x : Word) := x - (flags x >>> 31) * prime
@[plain_fn] def plus (x y : Word) := reduce (x + y)
@[plain_fn] def minus (x y : Word) := reduce (bias + x - y)

-- KoalaBear[X]/(X^4-3) as a quadratic tower. Even and odd parts have
-- 128-bit lanes, so the component products fit without cross-lane carries.
def splitPair (x : Word) :=
  let t := x ||| (x <<< 64)
  let mask := 0xffffffff000000000000000000000000ffffffff
  (t &&& mask, (t >>> 32) &&& mask)

def product (x y : Word) :=
  let (a,b) := splitPair x
  let (c,d) := splitPair y
  let modulus := 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffd
  let ac := wmulmod a c modulus
  let bd := wmulmod b d modulus
  -- With B = 2^128, MULMOD folds B² to 3. Even for the sums, the
  -- folded low and high coefficients are below 2^66 and 2^65.
  -- Subtracting ac and bd leaves nonnegative coefficients in both lanes.
  let cross := wmulmod (a+b) (c+d) modulus - ac - bd
  let z0 := wmod ((ac &&& wide) + 3 * (bd >>> 128)) prime
  let z1 := wmod (cross &&& wide) prime
  let z2 := wmod ((ac >>> 128) + (bd &&& wide)) prime
  let z3 := wmod (cross >>> 128) prime
  z0 + (z1 <<< 32) + (z2 <<< 64) + (z3 <<< 96)

@[plain_fn] def mul (x y : Word) := product x y

def swap (x mask n : Word) := ((x &&& mask) <<< n) ||| ((x >>> n) &&& mask)
@[plain_fn] def reverse128 (x : Word) :=
  let a := swap x 0x00ff00ff00ff00ff00ff00ff00ff00ff 8
  let b := swap a 0x0000ffff0000ffff0000ffff0000ffff 16
  let c := swap b 0x00000000ffffffff00000000ffffffff 32
  swap c 0xffffffffffffffff 64

def read (cd : Call) (atByte : Word) := reverse128 (cd atByte >>> 128)
end E4

-- Keep an independent set of arithmetic entry points for the array
-- transforms. Their underlying arithmetic is shared with E4.
namespace Fold
open E4
@[plain_fn] def plus (x y : Word) := reduce (x+y)
@[plain_fn] def minus (x y : Word) := reduce (bias+x-y)
@[plain_fn] def mul (x y : Word) := product x y
end Fold
