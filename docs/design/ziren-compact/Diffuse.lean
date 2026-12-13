import Lanes
open Adder Adder.Prelude E4 Lanes

-- Each lane is at most 35*(p-1). For the initial linear layer
-- return the new state, for subsequent layers return the residual.
@[plain_fn] def column (cd : Call) (i : Word) :=
  let pos := 32+32*i
  let x := cd (pos+128*(cd 0 &&& 3))
  let v := compact (x + cd pos + cd (pos+128) + cd (pos+256) + cd (pos+384))
  choose (cd 0 >>> 2) (minus (E4.read cd (544+16*i)) v) v

def verifyDiffuse (cd : Call) : May (List Nat) := do
  require! weq (dataSize cd) 608
  require! wlt (cd 0) 8
  return [column cd 0,column cd 1,column cd 2,column cd 3]
