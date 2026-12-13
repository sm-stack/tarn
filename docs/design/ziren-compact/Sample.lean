import Draw
open Adder Adder.Prelude FS
set_option maxHeartbeats 950000
set_option maxRecDepth 32000
set_option adder.kernelSeconds 18

-- Four draws at a time for out-of-domain points of dimension 9 to 20.
def verifySample (cd : Call) : May (List Nat) := do
  require! weq (dataSize cd) 64
  require! wlt (cd 32) 9
  let (h,n,a,b,ok) ← draw cd (cd 0) (cd 32)
  require! ok
  return [h,n,a &&& E4.wide,b &&& E4.wide,a >>> 128,b >>> 128]
