import Extension
open Adder Adder.Prelude E4
set_option maxHeartbeats 900000
set_option maxRecDepth 32000
set_option adder.kernelSeconds 18

-- Each base ALU row contributes five constraints to the Horner chain.
@[plain_fn] def baseRow (cd : Call) (acc i : Word) :=
  let x := cd 0
  let pos := 32+160*i
  let a := E4.read cd pos
  let b := E4.read cd (pos+16)
  let c := E4.read cd (pos+32)
  let s := plus (plus a b) (plus c (E4.read cd (pos+48)))
  let d := plus (E4.read cd (pos+64)) (E4.read cd (pos+80))
  let off := 672+48*i
  let z := E4.read cd off
  let u := E4.read cd (off+16)
  let v := E4.read cd (off+32)
  let t := plus (mul acc x) (mul s (minus s 1))
  let t := plus (mul t x) (mul a (minus (plus u v) z))
  let t := plus (mul t x) (mul b (minus u (plus z v)))
  let t := plus (mul t x) (mul c (minus z (mul u v)))
  plus (mul t x) (mul d (minus (mul z v) u))

def verifyArithmetic (cd : Call) : May (List Nat) := do
  require! weq (dataSize cd) 864
  let mut t := 0
  for i in [0:4] do
    t := baseRow cd t i
  return [t]
