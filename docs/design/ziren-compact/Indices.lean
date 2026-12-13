import Extension
open Adder Adder.Prelude E4

-- Consecutive LE32 words. The first block skips the grinding word.
def verifyIndices (cd : Call) : May (List Nat) := do
  require! weq (dataSize cd) 64
  let n := cd 32
  require! wlt n 25
  let mask := (1 <<< n)-1
  let a := reverse128 (cd 0 >>> 128)
  let b := reverse128 (cd 0 &&& wide)
  return [keccak cd [cd 0],a &&& mask,(a >>> 32) &&& mask,
          (a >>> 64) &&& mask,(a >>> 96) &&& mask,b &&& mask,
          (b >>> 32) &&& mask,(b >>> 64) &&& mask,(b >>> 96) &&& mask]
