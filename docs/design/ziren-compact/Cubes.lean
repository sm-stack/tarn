import Lanes
open Adder Adder.Prelude E4 Lanes

-- Four external S-box residuals, packed constants in ascending lanes.
@[plain_fn] def residual (cd : Call) (i : Word) :=
  let k := (cd 0 >>> (64*i)) &&& 0xffffffff
  minus (E4.read cd (160+16*i)) (cube (cd (32+32*i)) k)

def verifyCubes (cd : Call) : May (List Nat) := do
  require! weq (dataSize cd) 224
  return [residual cd 0,residual cd 1,residual cd 2,residual cd 3]
