import Setup
open Adder.Surface Adder.Surface.View
open Adder (choose weq wlt wiszero)
set_option maxHeartbeats 4000000
set_option maxRecDepth 32000

namespace Airbender

def register (cd : Call)
    (i : Nat) := swap32 (cd (4*i) >>> 224)

def timestamp (cd : Call)
    (i : Nat) :=
  let bit := 38*i
  let x := cd (128+(bit >>> 3)) >>> (218-(bit &&& 7))
  ((x >>> 19) &&& 0x7ffff, x &&& 0x7ffff)

-- Milestones 6 and 7 have respectively two and three set bits.
-- The fixed compression count contributes two more layers.
def chain (cd : Call) :=
  let m := register cd 29
  let depth := 4 + (m &&& 1) + register cd 26 + register cd 27
  (weq m 6 ||| weq m 7) &&& weq (register cd 28) 2 &&& wlt depth 17

-- Three leading zeros align the 357 u32 preimage to 45 words. The
-- transcript starts 12 bytes into word zero and ends at the memory cap.
def hashInitial (image : Array Nat) : View Nat := do
  let h ← View.keccakPrefixRange (header := [(image[0]!, 12, 20)]) (xs := image)
    (start := 1) (count := 44) (off := 0) (width := 32)
  return h ||| 0

def initialSeed : View Nat := do
  let cd ← context
  let mut image := Array.replicate 45 (0 : Nat)
  for i in [0:(← turns 33)] do
    let (lo, hi) := timestamp cd i
    let value := choose (weq i 32) finalPc (register cd i)
    let triple := (swap32 value <<< 64) ||| (swap32 lo <<< 32) ||| swap32 hi
    let j := 3+3*i
    let k := j >>> 3
    let bits := 32*(j &&& 7)
    image := image.set! k (image[k]! ||| ((triple <<< 160) >>> bits))
    image := image.set! (k+1) (triple <<< (416-bits))
  image := image.set! 12 (image[12]! ||| 0x01000000)
  for i in [0:(← turns 16)] do
    image := image.set! (13+i) capImage[i]!
    image := image.set! (29+i) (swap32 (cd (285+25*i) &&& digestMask))
  -- Keep the hash in a distinct frame even after do-block simplification.
  let h ← hashInitial image
  return h ||| 0

-- Register and PC boundary factors, then the three rational lookup sums.
def boundaries (s : Array Nat) : View Nat := do
  let cd ← context
  let mut reads := 1
  let mut writes := 1
  for i in [0:(← turns 33)] do
    let pc := weq i 32
    let v := choose pc finalPc (register cd i)
    let (lo, hi) := timestamp cd i
    let base := s[mem+6]! + choose pc 2 (s[mem]!*i)
    reads := mul reads (base + s[mem+2]!*lo + s[mem+3]!*hi +
      s[mem+4]!*(v &&& 65535) + s[mem+5]!*(v >>> 16))
    writes := mul writes (base + pc*4*s[mem+2]!)
  for i in [0:(← turns 4)] do
    reads := mul reads (mul s[i]! s[32+i]!)
    writes := mul writes (mul s[4+i]! s[36+i]!)
  let mut ok := weq reads writes
  for k in [0:(← turns 3)] do
    let mut n := 0
    let mut d := 1
    for i in [0:(← turns 4)] do
      let j := 8+8*k+i
      n := reduce (n*s[j+4]! + d*s[j]!)
      d := mul d s[j+4]!
    ok := ok &&& wiszero n &&& wlt 0 d
  return ok

end Airbender
