import Extension
open Adder Adder.Prelude E4

-- Transpose four E4 weights for evaluation against 1, x, x², x³.
@[plain_fn] def column (a b c d : Word) :=
  (a &&& 0xffffffff) + ((b &&& 0xffffffff) <<< 64) +
  ((c &&& 0xffffffff) <<< 128) + ((d &&& 0xffffffff) <<< 192)

def verifyPairs (cd : Call) : May (List Nat) := do
  require! weq (dataSize cd) 64
  let r := cd 0
  let s := cd 32
  let d := mul r s
  let b := minus r d
  let c := minus s d
  let a := minus (minus 1 r) c
  return [column a b c d,column (a >>> 32) (b >>> 32) (c >>> 32) (d >>> 32),
          column (a >>> 64) (b >>> 64) (c >>> 64) (d >>> 64),
          column (a >>> 96) (b >>> 96) (c >>> 96) (d >>> 96)]
