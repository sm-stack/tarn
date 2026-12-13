import Lanes
open Adder Adder.Prelude E4 Lanes

-- Scale the 15 live internal coordinates. With canonical input each
-- lane fits below p^2 + 16p. The overlapping batches share index 8.
@[plain_fn] def scale (cd : Call) (i : Word) :=
  let k := (cd 0 >>> (32*i)) &&& 0xffffffff
  let v := compact (cd 32 + spread (cd (96+32*i))*k)
  choose (cd 64) (minus (E4.read cd (352+16*i)) v) v

def verifyDiagonal (cd : Call) : May (List Nat) := do
  require! weq (dataSize cd) 480
  return [scale cd 0,scale cd 1,scale cd 2,scale cd 3,
          scale cd 4,scale cd 5,scale cd 6,scale cd 7]
