import Keccak
open Adder.Surface Adder.Surface.View

-- The first eight bytes of a calldata word as a little-endian lane.
private def little (w : Nat) :=
  let x := w >>> 192
  let a := ((x &&& 0x00ff00ff00ff00ff) <<< 8) ||| ((x >>> 8) &&& 0x00ff00ff00ff00ff)
  let b := ((a &&& 0x0000ffff0000ffff) <<< 16) ||| ((a >>> 16) &&& 0x0000ffff0000ffff)
  ((b &&& 0xffffffff) <<< 32) ||| (b >>> 32)

-- Byte-swap four independent lanes, keeping their order in the word.
def reverse4 (x : Nat) :=
  let m := 0x00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff
  let n := 0x0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff
  let p := 0x00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff
  let y := ((x &&& m) <<< 8) ||| ((x >>> 8) &&& m)
  let z := ((y &&& n) <<< 16) ||| ((y >>> 16) &&& n)
  ((z &&& p) <<< 32) ||| ((z >>> 32) &&& p)

-- The message ends at calldataLength. The load already zero-pads, so
-- insert the suffix only in the word spanning the first omitted byte.
private def padded (x off size : Nat) :=
  x ||| (shakeDomain <<< ((off+31-size)*8))

-- SHAKE256(tr || 00 00 || M, 64). Clear the two domain bytes before M.
def messageHash (len : Nat) : View Lanes := do
  let header := trBytes+2
  let size := len+header
  let last := size / rate
  let mut s := zeroState
  for b in [0:last+1] do
    let off := rate*b
    let ptr := messageOffset+off-header
    let first := (b == 0).toNat
    let a := reverse4 ((← loadWord 0)*first + padded (← loadWord ptr) off size * (1-first))
    let b1 := reverse4 ((← loadWord 32)*first + padded (← loadWord (ptr+32)) (off+32) size * (1-first))
    let domain := Adder.wnot ((first*65535) <<< 240)
    let c := reverse4 (padded ((← loadWord (ptr+64)) &&& domain) (off+64) size)
    let d := reverse4 (padded (← loadWord (ptr+96)) (off+96) size)
    let lastLane := little (padded (← loadWord (ptr+128)) (off+128) size) ^^^ ((b == last).toNat <<< 63)
    s ← rounds (absorb s
      (a >>> 192) ((a >>> 128) &&& laneMask) ((a >>> 64) &&& laneMask) (a &&& laneMask)
      (b1 >>> 192) ((b1 >>> 128) &&& laneMask) ((b1 >>> 64) &&& laneMask) (b1 &&& laneMask)
      (c >>> 192) ((c >>> 128) &&& laneMask) ((c >>> 64) &&& laneMask) (c &&& laneMask)
      (d >>> 192) ((d >>> 128) &&& laneMask) ((d >>> 64) &&& laneMask) (d &&& laneMask)
      lastLane)
  return s

-- Before draw i, no bit at or above i is set. Move the old bit at
-- the selected index to i, then overwrite that index. Rejection uses
-- bit = 0 and changes neither plane nor the sign cursor.
private def moveBit (v bit i set : Nat) :=
  let old := v &&& bit
  (v ^^^ old) ||| ((old != 0).toNat <<< i) ||| (bit * set)

-- Algorithm 29, SampleInBall. Squeeze more blocks on demand. Even one
-- round per block would exhaust transaction gas before the loop bound.
def challenge : View (Nat × Nat × Array Nat) := do
  let commitment := reverse4 (← loadWord keyBytes)
  let a := commitment >>> 192
  let b := (commitment >>> 128) &&& laneMask
  let c := (commitment >>> 64) &&& laneMask
  let d := commitment &&& laneMask
  let mut state := absorb zeroState a b c d shakeDomain 0 0 0 0 0 0 0 0 0 0 0 endBit
  let mut s := Array.replicate (finalBlocks*rateLanes) 0
  let mut signs := 0
  let mut i := N-TAU
  let mut pos := 0
  let mut neg := 0
  for block in [0:squeezeLimit] do
    state ← rounds state
    -- Expose only rate lanes to the byte-wise rejection sampler.
    s := s.set! 0 (state.a0 &&& laneMask)
    s := s.set! 1 (state.a1 &&& laneMask)
    s := s.set! 2 (state.a2 &&& laneMask)
    s := s.set! 3 (state.a3 &&& laneMask)
    s := s.set! 4 (state.a4 &&& laneMask)
    s := s.set! 5 (state.a0 >>> 128)
    s := s.set! 6 (state.a1 >>> 128)
    s := s.set! 7 (state.a2 >>> 128)
    s := s.set! 8 (state.a3 >>> 128)
    s := s.set! 9 (state.a4 >>> 128)
    s := s.set! 10 (state.a5 &&& laneMask)
    s := s.set! 11 (state.a6 &&& laneMask)
    s := s.set! 12 (state.a7 &&& laneMask)
    s := s.set! 13 (state.a8 &&& laneMask)
    s := s.set! 14 (state.a9 &&& laneMask)
    s := s.set! 15 (state.a5 >>> 128)
    s := s.set! 16 (state.a6 >>> 128)
    signs := signs ||| ((block == 0).toNat * (state.a0 &&& laneMask))
    for k in [0:rate] do
      let j := (s[k >>> 3]! >>> ((k &&& 7)*8)) &&& 255
      let take := ((block != 0 || k >= 8) && j <= i).toNat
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
def finalHash (buf : Array Nat) : View Lanes := do
  let mut s := zeroState
  for b in [0:finalBlocks] do
    let i := b*rateLanes
    s ← rounds (absorb s
      buf[i]! buf[i+1]! buf[i+2]! buf[i+3]! buf[i+4]! buf[i+5]!
      buf[i+6]! buf[i+7]! buf[i+8]! buf[i+9]! buf[i+10]! buf[i+11]!
      buf[i+12]! buf[i+13]! buf[i+14]! buf[i+15]! buf[i+16]!)
  return s
