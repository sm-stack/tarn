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

-- A five-byte window covers two consecutive 18-bit fields at either
-- bit offset (0 or 4). Reverse four such windows in parallel.
private def reverse5 (x : Nat) :=
  let outer := ((x &&& (lanes*255)) <<< 32) ||| ((x >>> 32) &&& (lanes*255))
  let inner := ((x &&& (lanes*0xff00)) <<< 16) ||| ((x >>> 16) &&& (lanes*0xff00))
  outer ||| inner ||| (x &&& (lanes*0xff0000))

-- Guard bits at both strict norm boundaries in all four lanes.
private def bounds (v : Nat) :=
  (v + lanes*(guardBit-BETA-1)) &&& (lanes*(guardBit+2*GAMMA1-BETA-1) - v)

private def coefficient (v pos neg i : Nat) :=
  let x := lanes*(Q+GAMMA1) - v
  let y := ((pos >>> i) &&& 1) + (Q-1) * ((neg >>> i) &&& 1)
  x ||| (y <<< 204)

-- Algorithm 27. Decode two coefficients per polynomial per iteration.
def unpack (pos neg : Nat) : View (Array Nat) := do
  let mut z := Array.replicate N 0
  for j in [0:N/2] do
    let i := 2*j
    let offset := zBits*i
    let ptr := keyBytes + challengeBytes + (offset >>> 3)
    let a := ((← loadWord ptr) >>> 216) ||| (((← loadWord (ptr+zBytes)) >>> 216) <<< 51)
    let b := ((← loadWord (ptr+2*zBytes)) >>> 216) ||| (((← loadWord (ptr+3*zBytes)) >>> 216) <<< 51)
    let raw := reverse5 (a ||| (b <<< 102)) >>> (offset &&& 7)
    let u := raw &&& (lanes*(2*GAMMA1-1))
    let v := (raw >>> zBits) &&& (lanes*(2*GAMMA1-1))
    require! (bounds u &&& bounds v &&& (lanes*guardBit)) == lanes*guardBit
    z := z.set! i (coefficient u pos neg i)
    z := z.set! (i+1) (coefficient v pos neg (i+1))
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
    -- Keep two adjacent digits in each 64-bit lane before transposing.
    for pair in [0:16] do
      let k := 2*pair
      let h := m >>> k
      let lo := digits p[j+k]! (h &&& rep4)
      let hi := digits p[j+k+1]! ((h >>> 1) &&& rep4)
      let w := lo ||| (hi <<< wBits)
      let mask := (1 <<< (2*wBits))-1
      a := a ||| ((w &&& mask) <<< (wBits*k))
      b := b ||| (((w >>> 64) &&& mask) <<< (wBits*k))
      c := c ||| (((w >>> 128) &&& mask) <<< (wBits*k))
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
