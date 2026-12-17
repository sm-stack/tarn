-- SPDX-License-Identifier: MIT
import Adder.Prelude
import Adder.Precompiles
set_option adder.coreOnly true
open Adder.Core
open Adder.Surface

namespace Field384
abbrev Limb := Nat
open scoped Adder.Surface.WordOps

/-- Big endian 128 + 256 bits. Field operations return canonical residues. -/
structure F where
  hi : Limb
  lo : Limb

structure Point where
  x : F
  y : F

def mask : Limb := 0xffffffffffffffffffffffffffffffff
def p : F := ⟨mask, 0xfffffffffffffffffffffffffffffffeffffffff0000000000000000ffffffff⟩
def n : F := ⟨mask, 0xffffffffffffffffc7634d81f4372ddf581a0db248b0a77aecec196accc52973⟩
def b : F := ⟨0xb3312fa7e23ee7e4988e056be3f82d19, 0x181d9c6efe8141120314088f5013875ac656398d8a2ed19d2a85c8edd3ec2aef⟩
def g : Point :=
  ⟨⟨0xaa87ca22be8b05378eb1c71ef320ad74, 0x6e1d3b628ba79b9859f741e082542a385502f25dbf55296c3a545e3872760ab7⟩,
   ⟨0x3617de4a96262c6f5d9e98bf9292dc29, 0xf8f41dbd289a147ce9da3113b5f0b8c00a60b1ce1d7e819d7a431d7c90ea0e5f⟩⟩
def zero : F := ⟨0, 0⟩
def one : F := ⟨0, 1⟩
def infinity : Point := ⟨zero, zero⟩
@[adder_pure] def isZero (x : F) : Nat := Adder.wiszero (x.hi ||| x.lo)
@[adder_pure] def equal (x y : F) : Nat := Adder.weq x.hi y.hi &&& Adder.weq x.lo y.lo
@[adder_pure] def below (x y : F) : Nat :=
  Adder.wlt x.hi y.hi ||| (Adder.weq x.hi y.hi &&& Adder.wlt x.lo y.lo)

-- Only the limb arithmetic wraps. Carry and borrow are explicit.

@[adder_pure] def carry (a b : Limb) : Limb := Adder.wlt a b

def plus (a b : F) : F :=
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
def pair (a : F) := (a.hi, a.lo)
def field (a : Nat × Nat) : F := ⟨a.1, a.2⟩

def addLimbs (ah al bh bl : Nat) : Nat × Nat :=
  pair (normalize (plus ⟨ah, al⟩ ⟨bh, bl⟩))

def add (a b : F) := field (addLimbs a.hi a.lo b.hi b.lo)

def subLimbs (ah al bh bl : Nat) : Nat × Nat :=
  let t := minus ⟨ah, al⟩ ⟨bh, bl⟩
  pair (minus ⟨t.hi &&& mask, t.lo⟩ ⟨0, (t.hi >>> 255) * 0x100000000ffffffffffffffff00000001⟩)

def sub (a b : F) := field (subLimbs a.hi a.lo b.hi b.lo)

def twice (a : F) : F := add a a
def triple (a : F) : F := add (twice a) a

-- Recover the high word of a 512-bit product by CRT mod 2^256 and 2^256-1.
def high (a b lo : Limb) : Limb :=
  let m := Adder.wmulmod a b 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
  m - lo - carry m lo

def wide (ah al bh bl : Nat) : Nat × Nat × Nat :=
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

def mulLimbs (ah al bh bl : Nat) : Nat × Nat :=
  let (hi, mid, lo) := wide ah al bh bl
  pair (solinas hi mid lo)

def mul (a b : F) := field (mulLimbs a.hi a.lo b.hi b.lo)

def sq (a : F) : F := mul a a

-- Both MODEXP layouts have a 64-byte output and nine input words.
def power (baseLen expLen a b c d mh ml : Nat) : View (Nat × Nat) :=
  let words := #[baseLen, expLen, 64, a, b, c, d, mh, ml]
  seq (m := View) (preArray .modexp words 0 9 1) fun result =>
  seq (m := View) (expect result []) fun hi =>
  seq (m := View) (preArray .modexp words 0 9 2) fun result =>
  seq (m := View) (expect result []) fun lo =>
  ret (hi, lo)

def scalarMul (ah al bh bl : Nat) : View (Nat × Nat) :=
  seq (m := View) (ret (wide ah al bh bl)) fun (hi, mid, lo) =>
  seq (power 96 32 hi mid lo 1 n.hi n.lo) fun (h, l) => ret (h, l)

-- Fermat, for m = n or p (both have low word > 2).
def inverse (ah al mh ml : Nat) : View (Nat × Nat) :=
  seq (power 64 64 ah al mh (ml - 2) mh ml) fun (h, l) => ret (h, l)

def read384 (off : Nat) : View F :=
  seq (View.loadWord off) fun top =>
  seq (View.loadWord (Adder.wadd off 16)) fun lo =>
  ret (⟨top >>> 128, lo⟩)

def readHash (hash : BytesSlice) : View F :=
  seq (m := View) (req (hash.len <= 48) (stringPayload "U384: not 384")) fun _ =>
  -- Load ending at the slice boundary. Mask bytes before the digest.
  let stop := Adder.wadd hash.off hash.len
  seq (View.loadWord (Adder.wsub stop 48)) fun hi =>
  seq (View.loadWord (Adder.wsub stop 32)) fun lo =>
  let bits : Limb := hash.len * 8
  ret ⟨(hi >>> 128) &&& ((1 <<< (bits - 256)) - 1) * (1 - carry bits 256),
          lo &&& ((1 <<< bits) - 1)⟩

def inputs (signature pubKey : BytesSlice) : View (F × F × Point) :=
  seq (m := View) (req (signature.len == 96 && pubKey.len == 96) (stringPayload "U384: not 768")) fun _ =>
  seq (read384 signature.off) fun r =>
  seq (read384 (Adder.wadd signature.off 48)) fun s =>
  seq (read384 pubKey.off) fun x =>
  seq (read384 (Adder.wadd pubKey.off 48)) fun y =>
  ret (r, s, ⟨x, y⟩)

def selectF (flag : Nat) (x y : F) : F :=
  ⟨Adder.choose flag x.hi y.hi, Adder.choose flag x.lo y.lo⟩

def selectPoint (flag : Nat) (x y : Point) : Point :=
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
