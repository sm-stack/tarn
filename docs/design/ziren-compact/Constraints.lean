import Extension
import Constants
open Adder Adder.Prelude E4
set_option maxHeartbeats 950000
set_option maxRecDepth 32000
set_option adder.kernelSeconds 18

-- The fixed polynomial has eight blocks of sixteen nonzero coefficients
-- followed by sixteen zeros each. Then come twenty single coefficients
-- alternating with zero, and a final fifteen zeros.
@[plain_fn] def constantPart (cd : Call) (x : Word) : May Nat := do
  let x2 := mul x x
  let x4 := mul x2 x2
  let x8 := mul x4 x4
  let x16 := mul x8 x8
  let mut b := 0
  for i in [0:((16+(dataSize cd &&& 31)) &&& 31)] do
    let row := constants[i]!
    for j in [0:8] do
      b := plus (mul b x) ((row >>> (32*j)) &&& 0xffffffff)
    if (i &&& 1) = 1 then
      b := mul b x16
  for i in [0:20] do
    let k := (constants[16+(i >>> 3)]! >>> (32*(i &&& 7))) &&& 0xffffffff
    b := mul (plus (mul b x) k) x
  return mul (mul (mul (mul b x8) x4) x2) x

def verifyConstraints (cd : Call) : May (List Nat) := do
  require! weq (dataSize cd) 9984
  let x := cd 0
  let mut a := cd 32
  for i in [0:310] do
    a := plus (mul a x) (cd (64+32*i))
  let b ← constantPart cd x
  return [a,b]
