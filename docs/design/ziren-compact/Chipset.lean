import Observe
open Adder Adder.Prelude FS
set_option maxHeartbeats 800000
set_option maxRecDepth 32000
set_option adder.kernelSeconds 18

def verifyChipset (cd : Call) : May (List Nat) := do
  require! weq (dataSize cd) 9152
  let offsets : Array Nat := #[32,36,680]
  let headers : Array Nat := #[0x07000000,0x28000000,0x0c000000]
  for i in [0:3] do
    require! weq (cd offsets[i]! >>> 224) headers[i]!
  let h ← observeChips cd
  -- A full last block leaves no unread words. Squeeze once more.
  let (d,n,a,u) ← squeeze cd h (dataSize cd &&& 31)
  let (e,m,b,v) ← squeeze cd d n
  let (f,k,c,w) ← squeeze cd e m
  require! u &&& v &&& w
  return [a,b,c,f,k]
