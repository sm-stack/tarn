import Extension
open Adder Adder.Prelude E4

-- Tie the final line challenge and 21 trace coordinates to the chip point.
def verifyLink (cd : Call) : May (List Nat) := do
  require! weq (dataSize cd) 736
  require! weq (cd 0) (E4.read cd 368)
  let mut valid := 1
  for i in [0:10] do
    valid := valid &&& weq (cd (32+32*i)) (cd (384+32*i))
  require! valid &&& weq (cd 352 >>> 128) (cd 704 >>> 128)
  return [minus 1 (cd 0)]
