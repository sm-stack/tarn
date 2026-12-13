import Extension
open Adder Adder.Prelude
set_option maxHeartbeats 950000
set_option maxRecDepth 32000
set_option adder.kernelSeconds 18

-- Four draws at a time for out-of-domain points of dimension 9 to 20.
def verifyFast (cd : Call) : May (List Nat) := do
  require! weq (dataSize cd) 64
  require! wlt (cd 32) 9
  let h := cd 0
  let n := cd 32
  let next := keccak cd [h]
  let last := keccak cd [next]
  let l := 32*(8-n)
  let r := 32*n
  let u := (h <<< l) ||| (next >>> r)
  let v := (next <<< l) ||| (last >>> r)
  let mask := 0x7fffffff7fffffff7fffffff7fffffff
  let a := E4.reverse128 (u >>> 128) &&& mask
  let b := E4.reverse128 (u &&& E4.wide) &&& mask
  let c := E4.reverse128 (v >>> 128) &&& mask
  let d := E4.reverse128 (v &&& E4.wide) &&& mask
  let rejected := E4.flags a ||| E4.flags b ||| E4.flags c ||| E4.flags d
  return [choose (weq n 8) next last,n &&& 7,a,b,c,d,wiszero rejected]
