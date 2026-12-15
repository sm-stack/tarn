import Ntt
import Keccak
open Adder.Surface Adder.Surface.View

-- HintBitUnpack, Algorithm 21. Check the cumulative weight, strict
-- ordering in each row, and zero padding after the last used index.
def hints : View (Array Nat) := do
  let start := keyBytes + hintOffset
  let mut masks := Array.replicate K 0
  let mut pos := 0
  for row in [0:K] do
    let stop ← byteAt (start+OMEGA+row)
    require! stop <= OMEGA
    require! pos <= stop
    let mut prev := 0
    let mut mask := 0
    for j in [0:stop-pos] do
      let k ← byteAt (start+pos+j)
      require! prev <= k
      prev := k+1
      mask := mask ||| (1 <<< k)
    masks := masks.set! row mask
    pos := stop
  for i in [0:OMEGA-pos] do
    require! (← byteAt (start+pos+i)) == 0
  return masks

private abbrev lanes : Nat := 1 + (1 <<< 51) + (1 <<< 102) + (1 <<< 153)
private abbrev guardBit : Nat := 1 <<< 19

-- Algorithm 27. Reverse four 24-bit windows in parallel, then select
-- the current 18 bits. Store the signed challenge as the fifth lane.
def unpack (pos neg : Nat) : View (Array Nat) := do
  let mut z := Array.replicate N 0
  for i in [0:N] do
    let ptr := keyBytes + challengeBytes + ((zBits*i) >>> 3)
    let a := ((← loadWord ptr) >>> 232) ||| (((← loadWord (ptr+zBytes)) >>> 232) <<< 51)
    let b := ((← loadWord (ptr+2*zBytes)) >>> 232) ||| (((← loadWord (ptr+3*zBytes)) >>> 232) <<< 51)
    let big := a ||| (b <<< 102)
    let raw := ((big &&& (lanes*255)) <<< 16) ||| (big &&& (lanes*65280)) |||
      ((big >>> 16) &&& (lanes*255))
    let v := (raw >>> ((zBits*i) &&& 7)) &&& (lanes*(2*GAMMA1-1))
    -- Strict norm bound for z = GAMMA1 - v in every lane.
    let lo := v + lanes*(guardBit-BETA-1)
    let hi := lanes*(guardBit+2*GAMMA1-BETA-1) - v
    require! (lo &&& hi &&& (lanes*guardBit)) == lanes*guardBit
    let x := lanes*(Q+GAMMA1) - v
    let y := ((pos >>> i) &&& 1) + (Q-1) * ((neg >>> i) &&& 1)
    z := z.set! i (x ||| (y <<< 204))
  return z

-- Shoup field for N⁻¹. The scaled product is below 2Q.
private abbrev invN : Nat := 35888059555733537
private abbrev alpha : Nat := 2*GAMMA2
private abbrev modulus : Nat := (Q-1)/alpha
private abbrev reciprocal : Nat := 11545612  -- ceil(2^41 / alpha)

-- Algorithms 36 and 40, Decompose and UseHint. Round ties down.
-- high = 44 wraps to zero, including the special case r = Q-1.
-- The sign test uses the unwrapped high value. Adding 43 implements
-- decrement modulo 44 when a hint meets a nonpositive low part.
private def digits (v h : Nat) :=
  let u := mul4 v invN
  let r := u - ((((u + rep4*(0x1000000-Q)) >>> 24) &&& rep4) * Q)
  let high := (((r + rep4*(GAMMA2-1)) * reciprocal) >>> 41) &&& (rep4*63)
  let nonpos := ((high*alpha + rep4*0x1000000 - r) >>> 24) &&& rep4
  let y := high + h + (h &&& nonpos)*(modulus-2)
  y - ((((y + rep4*(128-modulus)) >>> 7) &&& rep4)*modulus)

-- Algorithm 28, w1Encode. Transpose each group of 32 coefficients
-- into four row-major triples of SHAKE lanes.
def encode (mu : Lanes) (masks p scratch : Array Nat) : View (Array Nat) := do
  -- Reuse the sampler buffer. Its first 17 lanes are overwritten below.
  let mut buf := scratch
  buf := buf.set! 0 (mu.a0 &&& laneMask)
  buf := buf.set! 1 (mu.a1 &&& laneMask)
  buf := buf.set! 2 (mu.a2 &&& laneMask)
  buf := buf.set! 3 (mu.a3 &&& laneMask)
  buf := buf.set! 4 (mu.a4 &&& laneMask)
  buf := buf.set! 5 (mu.a0 >>> 128)
  buf := buf.set! 6 (mu.a1 >>> 128)
  buf := buf.set! 7 (mu.a2 >>> 128)
  for block in [0:N/32] do
    let j := block*32
    let m := ((masks[0]! >>> j) &&& 0xffffffff) ||| (((masks[1]! >>> j) &&& 0xffffffff) <<< 64) |||
      (((masks[2]! >>> j) &&& 0xffffffff) <<< 128) ||| ((masks[3]! >>> j) <<< 192)
    let mut a := 0
    let mut b := 0
    let mut c := 0
    let mut d := 0
    for k in [0:32] do
      let w := digits p[j+k]! ((m >>> k) &&& rep4)
      a := a ||| ((w &&& 63) <<< (wBits*k))
      b := b ||| (((w >>> 64) &&& 63) <<< (wBits*k))
      c := c ||| (((w >>> 128) &&& 63) <<< (wBits*k))
      d := d ||| ((w >>> 192) <<< (wBits*k))
    let base := muLanes + block*3
    buf := buf.set! base (a &&& laneMask)
    buf := buf.set! (base+1) ((a >>> 64) &&& laneMask)
    buf := buf.set! (base+2) (a >>> 128)
    buf := buf.set! (base+rowLanes) (b &&& laneMask)
    buf := buf.set! (base+rowLanes+1) ((b >>> 64) &&& laneMask)
    buf := buf.set! (base+rowLanes+2) (b >>> 128)
    buf := buf.set! (base+2*rowLanes) (c &&& laneMask)
    buf := buf.set! (base+2*rowLanes+1) ((c >>> 64) &&& laneMask)
    buf := buf.set! (base+2*rowLanes+2) (c >>> 128)
    buf := buf.set! (base+3*rowLanes) (d &&& laneMask)
    buf := buf.set! (base+3*rowLanes+1) ((d >>> 64) &&& laneMask)
    buf := buf.set! (base+3*rowLanes+2) (d >>> 128)
  buf := buf.set! finalLanes shakeDomain
  buf := buf.set! (finalBlocks*rateLanes-1) endBit
  return buf
