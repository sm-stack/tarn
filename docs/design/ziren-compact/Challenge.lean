import Transcript
open Adder Adder.Prelude FS
set_option maxHeartbeats 800000
set_option maxRecDepth 32000
set_option adder.kernelSeconds 18

def verifyChallenge (cd : Call) : May (List Nat) := do
  require! weq (dataSize cd) 64
  require! wlt (cd 32) 9
  let (h,n,x,ok) ← squeeze cd (cd 0) (cd 32)
  require! ok
  return [h,n,x]
