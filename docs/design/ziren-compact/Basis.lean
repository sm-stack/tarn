/- Evaluate a half or a full eight-element WHIR tensor basis in little
   endian order. First word scales the subcube of three coordinates. -/
import Extension
open Adder Adder.Prelude E4
set_option maxHeartbeats 700000
set_option maxRecDepth 32000
set_option adder.kernelSeconds 12

@[plain_fn] def split (v x : Word) :=
  let b := mul v x
  (minus v b,b)

def verifyBasis (cd : Call) : May (List Nat) := do
  require! weq (dataSize cd) 160
  let scale := choose (cd 128) (minus 1 (cd 0)) (cd 0)
  let (a,b) := split scale (cd 32)
  let (c,d) := split a (cd 64)
  let (e,f) := split b (cd 64)
  let (a0,a4) := split c (cd 96)
  let (a1,a5) := split e (cd 96)
  let (a2,a6) := split d (cd 96)
  let (a3,a7) := split f (cd 96)
  return [a0,a1,a2,a3,a4,a5,a6,a7]
