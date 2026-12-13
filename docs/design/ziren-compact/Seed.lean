/- Observe the two 256-element planes, then sample the GKR evaluation point. -/
import Draw
open Adder Adder.Prelude E4 FS
set_option maxHeartbeats 600000
set_option maxRecDepth 32000
set_option adder.kernelSeconds 15

def verifySeed (cd : Call) : May (List Nat) := do
  require! weq (dataSize cd) 8224
  let mut h := cd 0
  for i in [0:81] do
    let p := 32 + 100*i
    h := keccakOf cd [(h,0,32),(cd p,0,32),(cd (p+32),0,32),(cd (p+64),0,32),(cd (p+96),0,4)]
  h := keccakOf cd [(h,0,32),(cd 8132,0,32),(cd 8164,0,32),(cd 8196,0,28)]
  let (d1,n1,a,b,ok1) ← draw cd h (8+(dataSize cd &&& 31))
  let (d2,n2,c,d,ok2) ← draw cd d1 n1
  require! ok1 &&& ok2
  return [a &&& wide,b &&& wide,a >>> 128,b >>> 128,
    c &&& wide,d &&& wide,c >>> 128,d >>> 128,d2,n2]
