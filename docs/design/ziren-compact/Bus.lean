import Extension
import Selectors
open Adder Adder.Prelude E4
set_option maxHeartbeats 900000
set_option maxRecDepth 32000
set_option adder.kernelSeconds 18

-- A selector holds two opening indices, the chip, and a tag for a
-- plain, negative, negative sum, two-term or five-term interaction.
@[plain_fn] def interaction (cd : Call) (s : Word) : May Nat := do
  let pos := 544+16*(s &&& 1023)
  let x := E4.read cd pos
  let tag := (s >>> 23) &&& 3 -- low two bits of the tag
  let wideRow := (s >>> 25) &&& 1
  let mut value := x
  if (wideRow ||| weq tag 3) = 1 then
    let off := 544+16*((s >>> 10) &&& 1023)
    let base := cd (320+32*((s >>> 20) &&& 7))
    value := plus base (plus (mul (cd 96) x) (mul (cd 224) (E4.read cd off)))
    if wideRow = 1 then
      value := plus value (mul (cd 128) (E4.read cd (off+16)))
      value := plus value (mul (cd 256) (E4.read cd (off+32)))
      value := plus value (mul (cd 288) (E4.read cd (off+48)))
  else
    if tag = 2 then
      value := plus (plus x (E4.read cd (pos+16))) (plus (E4.read cd (pos+32)) (E4.read cd (pos+48)))
    if tag = 0 then
      value := x
    else
      value := minus 0 value
  return value

def verifyBus (cd : Call) : May (List Nat) := do
  require! weq (dataSize cd) 9600
  require! wlt (cd 0) 54
  let w := busRows[cd 0 >>> 2]! >>> (52*(cd 0 &&& 3))
  let a ← interaction cd w
  let b ← interaction cd (w >>> 26)
  return [a,b]
