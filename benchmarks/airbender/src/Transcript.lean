import Setup
set_option adder.coreOnly true
open Adder.Surface Adder.Surface.View
open scoped Adder.Surface.WordOps
open Adder (choose weq wlt wiszero)
set_option maxRecDepth 32000

namespace Airbender
open State (mem)

@[adder_pure] def register (cd : Call)
    (i : Nat) := ByteSwap.reverse32 (cd (4*i) >>> 224)

@[adder_pure] def timestamp (cd : Call)
    (i : Nat) :=
  let bit := 38*i
  let x := cd (128+(bit >>> 3)) >>> (218-(bit &&& 7))
  ((x >>> 19) &&& 0x7ffff, x &&& 0x7ffff)

-- Milestones 6 and 7 have respectively two and three set bits.
-- The fixed compression count contributes two more layers.
@[adder_pure] def chain (cd : Call) :=
  let m := register cd 29
  let depth := 4 + (m &&& 1) + register cd 26 + register cd 27
  (weq m 6 ||| weq m 7) &&& weq (register cd 28) 2 &&& wlt depth 17

-- Three leading zeros align the 357 u32 preimage to 45 words. The
-- transcript starts 12 bytes into word zero and ends at the memory cap.
def hashInitial (image : Array Nat) : View Nat := adder_do
  unchecked do
    let h ← View.keccakPrefixRange (header := [(image[0], 12, 20)]) (xs := image)
      (start := 1) (count := 44) (off := 0) (width := 32)
    return h

def initialSeed : View Nat := adder_do
  unchecked do
    let cd ← context
    let mut image := Array.replicate 45 (0 : Nat)
    for i in [0:33] do
      let (lo, hi) := timestamp cd i
      let value := choose (weq i 32) finalPc (register cd i)
      let triple := swapLanes ((value <<< 64) ||| (lo <<< 32) ||| hi)
      let j := 3+3*i
      let k := j >>> 3
      let bits := 32*(j &&& 7)
      image[k] := image[k] ||| ((triple <<< 160) >>> bits)
      image[k+1] := triple <<< (416-bits)
    image[12] := image[12] ||| 0x01000000
    for i in [0:16] do
      image[13+i] := capImage[i]
      image[29+i] := swapLanes (cd (285+25*i) &&& digestMask)
    let h ← hashInitial image
    return h

-- Register and PC boundary factors, then the three rational lookup sums.
def boundaries (s : Array Nat) : View Nat := adder_do
  unchecked do
    let cd ← context
    let mut reads := 1
    let mut writes := 1
    for i in [0:33] do
      let pc := weq i 32
      let v := choose pc finalPc (register cd i)
      let (lo, hi) := timestamp cd i
      let base := s[mem 6] + choose pc 2 (s[mem 0]*i)
      reads := mul reads (base + s[mem 2]*lo + s[mem 3]*hi +
        s[mem 4]*(v &&& 65535) + s[mem 5]*(v >>> 16))
      writes := mul writes (base + pc*4*s[mem 2])
    for i in [0:4] do
      reads := mul reads (mul s[i] s[32+i])
      writes := mul writes (mul s[4+i] s[36+i])
    let mut ok := weq reads writes
    for k in [0:3] do
      let mut n := 0
      let mut d := 1
      for i in [0:4] do
        let j := 8+8*k+i
        n := reduce (n*s[j+4] + d*s[j])
        d := mul d s[j+4]
      ok := ok &&& wiszero n &&& wlt 0 d
    return ok

end Airbender
