import Extension
open Adder Adder.Prelude E4
set_option maxHeartbeats 800000
set_option maxRecDepth 32000
set_option adder.kernelSeconds 18

namespace AIR

-- Dot product against positive powers, in reverse Horner order.
@[plain_fn] def evaluate (cd : Call) (atByte n : Word) : May Nat := do
  let mut acc := 0
  for j in [0:(n &&& 15)] do
    acc := mul (cd 32) (plus acc (E4.read cd (atByte+16*(n-1-j))))
  return acc

@[plain_fn] def publicRow (cd : Call) (i : Word) :=
  let x := E4.read cd (208+16*i)
  let publicValue := E4.read cd (160+4*i) &&& 0xffffffff
  mul x (minus publicValue (E4.read cd 192))

@[plain_fn] def selectRow (cd : Call) :=
  let t := E4.read cd 368
  let x := E4.read cd 416
  let y := E4.read cd 432
  let offset := mul t (minus y x)
  let a := minus (E4.read cd 384) (plus x offset)
  let b := minus (E4.read cd 400) (minus y offset)
  plus b (mul (cd 0) a)

end AIR

open AIR

def verifySelect (cd : Call) : May (List Nat) := do
  require! weq (dataSize cd) 576
  let mut value := 0
  let offsets : Array Nat := #[0,1,2,3,4,5,6,7]
  for i in [0:8] do
    value := plus (publicRow cd offsets[i]!) (mul (cd 0) value)
  let n := dataSize cd &&& 31
  let first ← evaluate cd 192 (11+n)
  let second ← evaluate cd 368 (13+n)
  let acc := plus (mul (cd 64) (cd 128)) (mul (cd 96) (plus value first))
  return [plus (mul (cd 64) acc) (mul (cd 96) (plus (selectRow cd) second))]
