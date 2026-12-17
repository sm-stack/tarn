import Keccak
set_option adder.coreOnly true
open Adder.Surface Adder.Surface.View
open scoped Adder.Surface.WordOps

-- The message ends at calldataLength. The load already zero-pads, so
-- insert the suffix only in the word spanning the first omitted byte.
@[adder_pure] private def padded (x off size : Nat) :=
  x ||| (shakeDomain <<< ((off+31-size)*8))

-- SHAKE256(tr || 00 00 || M, 64). Clear the two domain bytes before M.
def messageHash (len : Nat) : View Lanes := adder_do
  let header := trBytes+2
  let size := len+header
  let last := size / rate
  let mut s := zeroState
  for b in [0:last+1] do
    let off := rate*b
    let ptr := messageOffset+off-header
    let first := (b == 0).toNat
    let a := ByteSwap.reverse256 ((← View.loadWord 0)*first + padded (← View.loadWord ptr) off size * (1-first))
    let b1 := ByteSwap.reverse256 ((← View.loadWord 32)*first + padded (← View.loadWord (ptr+32)) (off+32) size * (1-first))
    let domain := Adder.wnot ((first*65535) <<< 240)
    let c := ByteSwap.reverse256 (padded ((← View.loadWord (ptr+64)) &&& domain) (off+64) size)
    let d := ByteSwap.reverse256 (padded (← View.loadWord (ptr+96)) (off+96) size)
    let lastLane := (ByteSwap.reverse256 (padded (← View.loadWord (ptr+128)) (off+128) size) &&& laneMask) ^^^ ((b == last).toNat <<< 63)
    s ← rounds (absorb s
      (a &&& laneMask) ((a >>> 64) &&& laneMask) ((a >>> 128) &&& laneMask) (a >>> 192)
      (b1 &&& laneMask) ((b1 >>> 64) &&& laneMask) ((b1 >>> 128) &&& laneMask) (b1 >>> 192)
      (c &&& laneMask) ((c >>> 64) &&& laneMask) ((c >>> 128) &&& laneMask) (c >>> 192)
      (d &&& laneMask) ((d >>> 64) &&& laneMask) ((d >>> 128) &&& laneMask) (d >>> 192)
      lastLane)
  return s

-- Before draw i, no bit at or above i is set. Move the old bit at
-- the selected index to i, then overwrite that index. Rejection uses
-- bit = 0 and changes neither plane nor the sign cursor.
@[adder_pure] private def moveBit (v bit i set : Nat) :=
  let old := v &&& bit
  (v ^^^ old) ||| ((old != 0).toNat <<< i) ||| (bit * set)

-- Algorithm 29, SampleInBall. Squeeze more blocks on demand. Even one
-- round per block would exhaust transaction gas before the loop bound.
def challenge : View (Nat × Nat × Array Nat) := adder_do
  unchecked do
    let commitment := ByteSwap.reverse256 (← View.loadWord keyBytes)
    let a := commitment >>> 192
    let b := (commitment >>> 128) &&& laneMask
    let c := (commitment >>> 64) &&& laneMask
    let d := commitment &&& laneMask
    let mut state := absorb zeroState d c b a shakeDomain 0 0 0 0 0 0 0 0 0 0 0 endBit
    let mut s := Array.replicate (finalBlocks*rateLanes) 0
    let mut signs := 0
    let mut i := N-TAU
    let mut pos := 0
    let mut neg := 0
    for block in [0:squeezeLimit] do
      state ← rounds state
      -- Expose only rate lanes to the byte-wise rejection sampler.
      s[0] := state.a0 &&& laneMask
      s[1] := state.a1 &&& laneMask
      s[2] := state.a2 &&& laneMask
      s[3] := state.a3 &&& laneMask
      s[4] := state.a4 &&& laneMask
      s[5] := state.a0 >>> 128
      s[6] := state.a1 >>> 128
      s[7] := state.a2 >>> 128
      s[8] := state.a3 >>> 128
      s[9] := state.a4 >>> 128
      s[10] := state.a5 &&& laneMask
      s[11] := state.a6 &&& laneMask
      s[12] := state.a7 &&& laneMask
      s[13] := state.a8 &&& laneMask
      s[14] := state.a9 &&& laneMask
      s[15] := state.a5 >>> 128
      s[16] := state.a6 >>> 128
      signs := signs ||| ((block == 0).toNat * (state.a0 &&& laneMask))
      let skip := (block == 0).toNat * 8
      for k in [skip:rate] do
        let j := (s[k >>> 3] >>> ((k &&& 7)*8)) &&& 255
        let take := (decide (j <= i)).toNat
        let bit := take <<< j
        let sign := signs &&& 1
        pos := moveBit pos bit i (1-sign)
        neg := moveBit neg bit i sign
        signs := signs >>> take
        i := i+take
        if i == N then break
      if i == N then break
    require! i == N
    return (pos, neg, s)

-- SHAKE256(mu || w1Encode(w1), 32). The encoder supplies complete
-- padded rate blocks in little-endian lane order.
def finalHash (buf : Array Nat) : View Lanes := adder_do
  unchecked do
    let mut s := zeroState
    for b in [0:finalBlocks] do
      let i := b*rateLanes
      s ← rounds (absorb s
        buf[i] buf[i+1] buf[i+2] buf[i+3] buf[i+4] buf[i+5]
        buf[i+6] buf[i+7] buf[i+8] buf[i+9] buf[i+10] buf[i+11]
        buf[i+12] buf[i+13] buf[i+14] buf[i+15] buf[i+16])
    return s
