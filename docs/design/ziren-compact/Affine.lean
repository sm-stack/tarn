import Accumulate
open Adder Adder.Prelude E4
set_option maxHeartbeats 950000
set_option maxRecDepth 32000
set_option adder.kernelSeconds 18

@[plain_fn] def interpolate (a b x : Word) := plus a (mul x (minus b a))

-- The point and randomness are right aligned. The last five coordinates
-- select the final polynomial via an eight-element basis and two lines.
@[plain_fn] def equality (cd : Call) (k : Word) : May Nat := do
  let mut factor := cd 32
  for i in [0:(k &&& 31)] do
    let atByte := 544-32*i
    let y := cd atByte
    let x := cd (atByte+512)
    factor := mul factor (plus (minus 1 y) (mul x (minus (plus y y) 1)))
  return factor

def verifyAffine (cd : Call) : May (List Nat) := do
  require! weq (dataSize cd) 2016
  let k := cd 0
  require! wlt k 17
  let factor ← equality cd k
  let offsets : Array Nat := #[1504,1632,1760,1888]
  let mut a := 0
  let mut b := 0
  let mut c := 0
  let mut d := 0
  for i in [0:4] do
    let result ← accumulate cd 1248 offsets[i]! 8
    a := b
    b := c
    c := d
    d := result
  let u := interpolate a b (cd 1184)
  let v := interpolate c d (cd 1184)
  return [mul factor (interpolate u v (cd 1216))]
