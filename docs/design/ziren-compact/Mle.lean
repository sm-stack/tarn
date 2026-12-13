/- Evaluate a 256-element multilinear extension. The first eight words
   are challenges in fold order. The remaining coefficients are LE128. -/
import Extension
open Adder Adder.Prelude E4
set_option maxHeartbeats 600000
set_option maxRecDepth 32000
set_option adder.kernelSeconds 12

@[plain_fn] def interpolate (a b x : Word) := plus a (mul x (minus b a))

@[plain_fn] def foldPair (v x : Word) :=
  interpolate (reverse128 (v >>> 128)) (reverse128 (v &&& wide)) x

@[plain_fn] def block4 (cd : Call) (pos : Word) :=
  interpolate (foldPair (cd pos) (cd 0)) (foldPair (cd (pos+32)) (cd 0)) (cd 32)

@[plain_fn] def term (cd : Call) (i j : Word) :=
  let x := cd (96+32*j)
  choose ((i >>> j) &&& 1) x (minus 1 x)

@[plain_fn] def weighted (cd : Call) (i value : Word) :=
  let a := mul (term cd i 0) (term cd i 1)
  let b := mul (term cd i 2) (term cd i 3)
  mul (mul a b) (mul value (term cd i 4))

def verifyMle (cd : Call) : May (List Nat) := do
  require! weq (dataSize cd) 4352
  let v := E4.read cd 4336
  let last := cd 4336 >>> 128
  let repeated := last + (last <<< 128)
  let mut sum := v
  for i in [0:((dataSize cd >>> 7) - 2) &&& 63] do
    let pos := 256 + 128*i
    let diff := (cd pos ^^^ repeated) ||| (cd (pos+32) ^^^ repeated) |||
      (cd (pos+64) ^^^ repeated) ||| (cd (pos+96) ^^^ repeated)
    if wiszero diff = 0 then
      let y := interpolate (block4 cd pos) (block4 cd (pos+64)) (cd 64)
      let prod := weighted cd i (minus y v)
      sum := plus sum prod
  return [sum]
