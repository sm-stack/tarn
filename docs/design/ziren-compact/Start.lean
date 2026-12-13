/- Check grinding and sample the initial LogUp challenges. Return the seven live registers and sampler state. -/
import Draw
open Adder Adder.Prelude E4 FS
set_option maxHeartbeats 900000
set_option maxRecDepth 32000
set_option adder.kernelSeconds 18

@[plain_fn] def weights (first second : Word) :=
  let x := first &&& wide
  let y := second &&& wide
  let z := first >>> 128
  let w := second >>> 128
  let a := minus 1 y
  let b := mul z a
  let c := mul y z
  let e := minus a b
  let f := minus y c
  let g := mul w e
  let k := mul w f
  (x,minus f k,minus c (mul w c),minus e g,minus b (mul w b),g,k)

def verifyStart (cd : Call) : May (List Nat) := do
  require! weq (dataSize cd) 32
  let initial := cd 0
  let ground := wiszero (initial &&& (0xffff3f <<< 232))
  let (h,left,first,second,ok) ← draw cd initial (7+(dataSize cd &&& 31))
  require! ok &&& ground
  let (x,a,b,c,d,e,f) := weights first second
  return [x,a,b,c,d,e,f,h,left]
