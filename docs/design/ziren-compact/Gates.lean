import Accumulate
open Adder Adder.Prelude E4
set_option maxHeartbeats 1000000
set_option maxRecDepth 32000
set_option adder.kernelSeconds 18

-- The coordinates of the two points occur in opposite orders.
@[plain_fn] def equality (cd : Call) : May Nat := do
  let mut eq := 1
  for i in [0:((22+(dataSize cd &&& 31)) &&& 31)] do
    let x := E4.read cd (464+16*i)
    let y := choose (weq i 21) (cd 96) (E4.read cd (448-16*i))
    eq := mul eq (plus (minus (minus 1 y) x) (mul y (x+x)))
  return eq

@[plain_fn] def gatePrefix (cd : Call) :=
  let a := mul (E4.read cd 720) (E4.read cd 704)
  let t := E4.read cd 688
  mul (E4.read cd 656) (mul (E4.read cd 672) (plus t (mul a (minus 1 t))))

-- Mix the base and extension ALUs and the next two chip openings.
def verifyGates (cd : Call) : May (List Nat) := do
  require! weq (dataSize cd) 6272
  let eq ← equality cd
  let sizes : Array Nat := #[52,88,13,12]
  let mut value := 0
  let mut pos := 3632
  for i in [0:4] do
    let n := sizes[i]!
    let part ← accumulate cd 816 pos n
    let row := choose (wlt i 2) (cd (32+32*i)) 0
    value := plus (mul (cd 0) value) (mul eq (plus row part))
    pos := pos+16*n
  return [eq,value,gatePrefix cd,minus 1 (E4.read cd 800),
          E4.read cd 640,E4.read cd 624,E4.read cd 608]
