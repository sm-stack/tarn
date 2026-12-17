-- SPDX-License-Identifier: MIT
import Adder.Prelude
import Adder.Precompiles
set_option adder.coreOnly true
open Adder.Core
open Adder.Surface

namespace Field384
@[adder_pure] abbrev Limb := Nat
open scoped Adder.Surface.WordOps

/-- Big endian 128 + 256 bits. Field operations return canonical residues. -/
structure F where
  hi : Limb
  lo : Limb

structure Point where
  x : F
  y : F

@[adder_pure] def mask : Limb := 0xffffffffffffffffffffffffffffffff
@[adder_pure] def p : F := ⟨mask, 0xfffffffffffffffffffffffffffffffeffffffff0000000000000000ffffffff⟩
@[adder_pure] def n : F := ⟨mask, 0xffffffffffffffffc7634d81f4372ddf581a0db248b0a77aecec196accc52973⟩
def b : F := ⟨0xb3312fa7e23ee7e4988e056be3f82d19, 0x181d9c6efe8141120314088f5013875ac656398d8a2ed19d2a85c8edd3ec2aef⟩
@[adder_pure] def g : Point :=
  ⟨⟨0xaa87ca22be8b05378eb1c71ef320ad74, 0x6e1d3b628ba79b9859f741e082542a385502f25dbf55296c3a545e3872760ab7⟩,
   ⟨0x3617de4a96262c6f5d9e98bf9292dc29, 0xf8f41dbd289a147ce9da3113b5f0b8c00a60b1ce1d7e819d7a431d7c90ea0e5f⟩⟩
@[adder_pure] def zero : F := ⟨0, 0⟩
@[adder_pure] def one : F := ⟨0, 1⟩
@[adder_pure] def infinity : Point := ⟨zero, zero⟩
@[adder_pure] def isZero (x : F) : Nat := Adder.wiszero (x.hi ||| x.lo)
@[adder_pure] def equal (x y : F) : Nat := Adder.weq x.hi y.hi &&& Adder.weq x.lo y.lo
@[adder_pure] def below (x y : F) : Nat :=
  Adder.wlt x.hi y.hi ||| (Adder.weq x.hi y.hi &&& Adder.wlt x.lo y.lo)

-- Only the limb arithmetic wraps. Carry and borrow are explicit.

@[adder_pure] def carry (a b : Limb) : Limb := Adder.wlt a b

@[adder_pure] def plus (a b : F) : F :=
  let lo := a.lo + b.lo
  ⟨a.hi + b.hi + carry lo a.lo, lo⟩

def minus (a b : F) : F :=
  ⟨a.hi - b.hi - carry a.lo b.lo, a.lo - b.lo⟩

-- Input below 2p. Adding the complement of p exposes the comparison in bit 384.
def normalize (a : F) : F :=
  let t := plus a ⟨0, 0x100000000ffffffffffffffff00000001⟩
  let k := t.hi >>> 128
  ⟨(a.hi + k * carry t.lo a.lo) &&& mask, a.lo + k * 0x100000000ffffffffffffffff00000001⟩

-- Closed frames use a flat list of arguments and right-associated results.
@[adder_pure] def pair (a : F) := (a.hi, a.lo)
@[adder_pure] def field (a : Nat × Nat) : F := ⟨a.1, a.2⟩

@[plain_fn] def addLimbs (ah al bh bl : Nat) : Nat × Nat :=
  pair (normalize (plus ⟨ah, al⟩ ⟨bh, bl⟩))

@[adder_pure] def add (a b : F) := field (addLimbs a.hi a.lo b.hi b.lo)

@[plain_fn] def subLimbs (ah al bh bl : Nat) : Nat × Nat :=
  let t := minus ⟨ah, al⟩ ⟨bh, bl⟩
  pair (minus ⟨t.hi &&& mask, t.lo⟩ ⟨0, (t.hi >>> 255) * 0x100000000ffffffffffffffff00000001⟩)

@[adder_pure] def sub (a b : F) := field (subLimbs a.hi a.lo b.hi b.lo)

@[adder_pure] def twice (a : F) : F := add a a
@[adder_pure] def triple (a : F) : F := add (twice a) a

-- Recover the high word of a 512-bit product by CRT mod 2^256 and 2^256-1.
def high (a b lo : Limb) : Limb :=
  let m := Adder.wmulmod a b 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
  m - lo - carry m lo

@[plain_fn] def wide (ah al bh bl : Nat) : Nat × Nat × Nat :=
  let a : F := ⟨ah, al⟩
  let b : F := ⟨bh, bl⟩
  let lo := a.lo * b.lo
  let ab := a.lo * b.hi
  let ba := a.hi * b.lo
  let mid := high a.lo b.lo lo + ab
  let mid' := mid + ba
  let hi := a.hi * b.hi + high a.lo b.hi ab + high a.hi b.lo ba
  (hi + carry mid ab + carry mid' ba, mid', lo)

-- B = 2^128, c = 2^96 - 2^32 + 1. B³ = B+c, B⁵ = B+c+cB² mod p.
-- The three columns stay below 2^226. The last carry fits in 98 bits.
def solinas (hi mid lo : Limb) : F :=
  let c : Limb := 0xffffffffffffffff00000001
  let h0 := mid >>> 128
  let h1 := hi &&& mask
  let h2 := hi >>> 128
  let t0 := (lo &&& mask) + (h0 + h2) * c
  let t1 := (lo >>> 128) + h0 + h2 + h1 * c + (t0 >>> 128)
  let t2 := (mid &&& mask) + h1 + h2 * c + (t1 >>> 128)
  let rem : F := ⟨t2 &&& mask, (t1 <<< 128) ||| (t0 &&& mask)⟩
  normalize (plus rem ⟨0, (t2 >>> 128) * 0x100000000ffffffffffffffff00000001⟩)

@[plain_fn] def mulLimbs (ah al bh bl : Nat) : Nat × Nat :=
  let (hi, mid, lo) := wide ah al bh bl
  pair (solinas hi mid lo)

@[adder_pure] def mul (a b : F) := field (mulLimbs a.hi a.lo b.hi b.lo)

@[adder_pure] def sq (a : F) : F := mul a a

-- Both MODEXP layouts have a 64-byte output and nine input words.
def power (baseLen expLen a b c d mh ml : Nat) : View (Nat × Nat) := adder_do
  let words := #[baseLen, expLen, 64, a, b, c, d, mh, ml]
  let some hi ← preArray .modexp words 0 9 1 | revert! []
  let some lo ← preArray .modexp words 0 9 2 | revert! []
  return (hi, lo)

def scalarMul (ah al bh bl : Nat) : View (Nat × Nat) := adder_do
  let (hi, mid, lo) := wide ah al bh bl
  power 96 32 hi mid lo 1 n.hi n.lo

-- Fermat, for m = n or p (both have low word > 2).
def inverse (ah al mh ml : Nat) : View (Nat × Nat) := adder_do
  power 64 64 ah al mh (ml - 2) mh ml

def read384 (off : Nat) : View F := adder_do
  let top ← View.loadWord off
  let lo ← View.loadWord (Adder.wadd off 16)
  return ⟨top >>> 128, lo⟩

def readHash (hash : BytesSlice) : View F := adder_do
  require! hash.len <= 48, stringPayload "U384: not 384"
  -- Load ending at the slice boundary. Mask bytes before the digest.
  let stop := Adder.wadd hash.off hash.len
  let hi ← View.loadWord (Adder.wsub stop 48)
  let lo ← View.loadWord (Adder.wsub stop 32)
  let bits : Limb := hash.len * 8
  return ⟨(hi >>> 128) &&& ((1 <<< (bits - 256)) - 1) * (1 - carry bits 256),
          lo &&& ((1 <<< bits) - 1)⟩

def inputs (signature pubKey : BytesSlice) : View (F × F × Point) := adder_do
  require! signature.len == 96 && pubKey.len == 96, stringPayload "U384: not 768"
  let r ← read384 signature.off
  let s ← read384 (Adder.wadd signature.off 48)
  let x ← read384 pubKey.off
  let y ← read384 (Adder.wadd pubKey.off 48)
  return (r, s, ⟨x, y⟩)

@[adder_pure] def selectF (flag : Nat) (x y : F) : F :=
  ⟨Adder.choose flag x.hi y.hi, Adder.choose flag x.lo y.lo⟩

@[adder_pure] def selectPoint (flag : Nat) (x y : Point) : Point :=
  ⟨selectF flag x.x y.x, selectF flag x.y y.y⟩

def canonical (x m : F) := Adder.wiszero (isZero x) &&& below x m

def validLimbs (rh rl sh sl xh xl yh yl : Nat) : Nat :=
  let r : F := ⟨rh, rl⟩
  let s : F := ⟨sh, sl⟩
  let q : Point := ⟨⟨xh, xl⟩, ⟨yh, yl⟩⟩
  canonical r n &&& canonical s n &&& canonical q.x p &&& canonical q.y p &&&
    equal (sq q.y) (add (mul q.x (sub (sq q.x) ⟨0, 3⟩)) b)

@[plain_fn] def valid (r s : F) (q : Point) :=
  validLimbs r.hi r.lo s.hi s.lo q.x.hi q.x.lo q.y.hi q.y.lo

end Field384
