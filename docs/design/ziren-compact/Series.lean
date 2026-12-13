import Extension
open Adder Adder.Prelude E4

-- Return the next eight powers, starting at x times the previous power.
def verifySeries (cd : Call) : May (List Nat) := do
  require! weq (dataSize cd) 64
  let x := cd 0
  let a := mul x (cd 32)
  let b := mul x a
  let c := mul x b
  let d := mul x c
  let e := mul x d
  let f := mul x e
  let g := mul x f
  return [a,b,c,d,e,f,g,mul x g]
