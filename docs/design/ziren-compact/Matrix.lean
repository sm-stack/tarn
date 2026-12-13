/- Pack four rows of multiplication by each of two E4 basis weights. -/
import Extension
open Adder Adder.Prelude E4

def row (a b c d : Word) := a + (b <<< 64) + (c <<< 128) + (d <<< 192)

@[plain_fn] def matrix (q : Word) :=
  let a := q &&& 0xffffffff
  let b := (q >>> 32) &&& 0xffffffff
  let c := (q >>> 64) &&& 0xffffffff
  let d := q >>> 96
  let t := wmod (3*b) prime
  let u := wmod (3*c) prime
  let v := wmod (3*d) prime
  (row a v u t,row b a v u,row c b a v,row d c b a)

def verifyMatrix (cd : Call) : May (List Nat) := do
  require! weq (dataSize cd) 64
  let (a,b,c,d) := matrix (cd 0)
  let (e,f,g,h) := matrix (cd 32)
  return [a,b,c,d,e,f,g,h]
