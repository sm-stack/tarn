import Observe
open Adder Adder.Prelude E4 FS
set_option maxHeartbeats 900000
set_option maxRecDepth 32000
set_option adder.kernelSeconds 18

def verifyJagged (cd : Call) : May (List Nat) := do
  require! weq (dataSize cd) 9216
  require! weq (cd 9152) (cd 9184)
  let h ← observeChips cd
  let (d,n,a,b,u) ← draw cd h (dataSize cd &&& 31)
  let (e,m,c,d',v) ← draw cd d n
  let (f,k,x,w) ← squeeze cd e m
  let (g,l,y,z) ← squeeze cd f k
  require! u &&& v &&& w &&& z
  return [a &&& wide,b &&& wide,a >>> 128,b >>> 128,
    c &&& wide,d' &&& wide,c >>> 128,d' >>> 128,x,y,g,l]
