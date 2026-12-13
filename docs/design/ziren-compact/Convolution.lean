import Extension
open Adder Adder.Prelude E4
set_option maxHeartbeats 1100000
set_option maxRecDepth 32000
set_option adder.kernelSeconds 18

-- Project an extension-ALU operand onto (x^3,x^2,x,1).
@[plain_fn] def project (cd : Call) (pos : Word) :=
  let x := cd 0
  let a := plus (mul x (E4.read cd pos)) (E4.read cd (pos+16))
  plus (mul x (plus (mul x a) (E4.read cd (pos+32)))) (E4.read cd (pos+48))

-- Starting at T^4 u = 3u, descend to T^3 u, T^2 u and T u.
-- Each step multiplies the projection by x and corrects the
-- coefficient crossing the boundary by (1 - 3*x^4).
@[plain_fn] def convolution (cd : Call) (pos base correction : Word) :=
  let x := cd 0
  let r := plus (mul x (plus base (plus base base))) (mul correction (E4.read cd pos))
  let q := plus (mul x r) (mul correction (E4.read cd (pos+16)))
  let p := plus (mul x q) (mul correction (E4.read cd (pos+32)))
  plus (plus (mul base (E4.read cd 256)) (mul p (E4.read cd 272)))
    (plus (mul q (E4.read cd 288)) (mul r (E4.read cd 304)))

def verifyConvolution (cd : Call) : May (List Nat) := do
  require! weq (dataSize cd) 352
  let x := cd 0
  let x2 := mul x x
  let step := mul x2 x2
  let correction := minus 1 (plus step (plus step step))
  let a := E4.read cd 32
  let b := E4.read cd 48
  let c := E4.read cd 64
  let s := plus (plus a b) (plus c (E4.read cd 80))
  let d := plus (E4.read cd 96) (E4.read cd 112)
  let z := project cd 128
  let u := project cd 192
  let v := project cd 256
  let t := plus (mul x (cd 320)) (mul s (minus s 1))
  let t := plus (mul t step) (mul a (minus (plus u v) z))
  let t := plus (mul t step) (mul b (minus u (plus z v)))
  let t := plus (mul t step) (mul c (minus (convolution cd 192 u correction) z))
  return [plus (mul t step) (mul d (minus u (convolution cd 128 z correction)))]
