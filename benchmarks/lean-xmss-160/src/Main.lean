/- leanXMSS-160 verification on canonical Solidity calldata. Signing and
   the one-use policy for leaf indices are outside this entry. -/
import Tarn.Prelude
open Tarn.Surface
open Tarn.Surface.Pure hiding foldRange mapRange

def node (x : Nat) : BytesN 20 := ⟨x⟩

-- Pair adjacent digits, then nibbles. Each byte sums to at most 12.
-- The largest prefix sum is 240, so multiplication has no byte carries.
def digitSum (digestWord : Nat) : Nat :=
  let d := digestWord >>> 96
  let pairs := 0x3333333333333333333333333333333333333333
  let nibbles := 0x0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
  let x := (d &&& pairs) + ((d >>> 2) &&& pairs)
  let y := (x &&& nibbles) + ((x >>> 4) &&& nibbles)
  ((y * 0x0101010101010101010101010101010101010101) >>> 152) &&& 255

-- ADRSc starts with nine zero bytes, a tag and the big-endian leaf index.
def header (tag e : Nat) : BytesN 14 := ⟨(tag <<< 176) ||| (e <<< 144)⟩

-- Complementing the digest makes each digit the number of remaining steps.
def endpoint (cd : Call) (seed addr counts pos i : Nat) : Nat :=
  let start := cd (pos + 20*i)
  let steps := (counts >>> (254 - 2*i)) &&& 3
  let step := fun j h => digest cd (node seed, (⟨addr⟩ : BytesN 14), Bytes7.ofU32 i,
    Tarn.Surface.UInt8.ofNat j, node h)
  let last := fun h => step 2 h
  let two := fun h => last (step 1 h)
  if steps = 0 then start else
  if steps = 1 then last start else
  if steps = 2 then two start else two (step 0 start)

-- Two packed arrays share a single 1,642-byte hash preimage.
def leaf (cd : Call) (seed addr counts pos : Nat) : Nat :=
  let lo := mapRange 40 fun i => node (endpoint cd seed addr counts pos i)
  let hi := mapRange 40 fun i => node (endpoint cd seed addr counts pos (40+i))
  digest cd (node seed, (⟨(1 <<< 176) ||| addr⟩ : BytesN 14), Bytes8.zero, lo, hi)

def climb (cd : Call) (seed e pos start : Nat) : Nat :=
  foldRange 0 32 start fun i h =>
    let sibling := cd (pos + 20*i)
    let right := (e &&& (1 <<< i)) != 0
    digest cd (node seed, header 2 0, Bytes8.tree (i+1) e,
      node (if right then sibling else h), node (if right then h else sibling))

-- 00 || 12 || "leanXMSS:160-v1" || three zero bytes.
def frame : BytesN 20 :=
  ⟨0x00126c65616e584d53533a3136302d7631000000000000000000000000000000⟩

def messageDigest (cd : Call) : Nat :=
  digest cd (node (cd 328), node (cd 132), node (cd 152), frame, cd 228,
    (⟨cd 260⟩ : Bytes8), high4 (cd 324))

def accepts (cd : Call) : Nat :=
  let d := messageDigest cd
  if digitSum d = 160 then
    let e := cd 324 >>> 224
    let seed := cd 132
    let top := climb cd seed e 1948 (leaf cd seed (e <<< 144) (Tarn.wnot d) 348)
    ((top >>> 96) == (cd 152 >>> 96)).toNat
  else 0

def verify : Pure (List Nat) := do
  require! (← callValue) == 0
  require! (← calldataLength) == 2596
  require! (← readU32 0) == 0xde8f50a1
  let cd ← context
  require! cd 4 == 96 && cd 36 == 192 && cd 68 == 288
  require! cd 100 == 40 && cd 196 == 40 && cd 292 == 2264
  require! (cd 172 >>> 64) == 0 && (cd 268 >>> 64) == 0 && (cd 2588 >>> 192) == 0
  return [accepts cd]
