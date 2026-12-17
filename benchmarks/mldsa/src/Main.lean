import Decode
import Shake
set_option adder.coreOnly true
open Adder.Surface Adder.Surface.View
open scoped Adder.Surface.WordOps

-- Convert four little-endian SHAKE lanes back to a calldata word.
@[adder_pure] def commitment (a b c d : Nat) : Nat :=
  ByteSwap.reverse256 (Adder.Swar.join4 (a &&& laneMask, b &&& laneMask, c &&& laneMask, d &&& laneMask))

/-- Pure ML-DSA-44 with empty context, FIPS 204 Algorithms 3 and 8.
    Calldata is the authenticated Fireblocks payload (tr, t1Hat, AHat),
    followed by sigEncode and the raw message. The caller checks the blob
    and signature lengths before concatenation. Only a true return accepts. -/
def verify : View (List Nat) := adder_do
  require! (← View.callValue) == 0
  let size ← View.calldataLength
  require! size >= messageOffset
  -- Decode hints and c̃, sample the challenge, unpack z and check its norm.
  let h ← hints
  let (pos, neg, scratch) ← challenge
  let zc ← unpack pos neg
  -- ExpandA and NTT(2^D t1) are precomputed during key registration.
  let transformed ← forward zc
  let product ← matrix transformed
  let w ← inverse product
  -- Hash the message, apply UseHint, encode w1 and compare c̃' with c̃.
  let mu ← messageHash (size - messageOffset)
  let preimage ← encode mu h w scratch
  let digest ← finalHash preimage
  let expected := commitment digest.a0 digest.a1 digest.a2 digest.a3
  return [(expected == (← View.loadWord keyBytes)).toNat]
