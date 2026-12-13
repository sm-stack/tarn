/- LogUp circuit output. The entry supplies two equal planes of canonical
   extension elements from the decoded proof, numerators first. -/
import Extension
open Adder Adder.Prelude E4
set_option maxHeartbeats 600000
set_option maxRecDepth 32000
set_option adder.kernelSeconds 12

def verifyFractions (cd : Call) : May (List Nat) := do
  let length := dataSize cd
  require! weq (length &&& 31) 0
  require! wlt 0 length
  require! wlt length 65536
  let count := (length >>> 5) &&& 2047
  let mut num := 0
  let mut den := 1
  for i in [0:count] do
    let left := cd (16*i) >>> 128
    let right := cd ((length >>> 1)+16*i) >>> 128
    -- Skip the neutral pair only after checking both raw LE encodings.
    if (wiszero left &&& weq right (1 <<< 120)) = 0 then
      let a := reverse128 left
      let b := reverse128 right
      num := plus (mul num b) (mul a den)
      den := mul den b
  require! wiszero num
  require! den
  return [1]
