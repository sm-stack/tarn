/- Fold five rows against the same transposed weights. Canonical inputs
   keep the four products in each extracted lane below 2^64. -/
import Extension
open Adder Adder.Prelude E4
set_option maxHeartbeats 850000
set_option maxRecDepth 32000
set_option adder.kernelSeconds 16

def spread (x : Word) :=
  let v := ((x &&& 0xffffffffffffffff0000000000000000) <<< 64) ||| (x &&& 0xffffffffffffffff)
  ((v &&& 0xffffffff000000000000000000000000ffffffff00000000) <<< 32) |||
    (v &&& 0xffffffff000000000000000000000000ffffffff)

def dot (x y : Word) := (x*y) >>> 192

@[plain_fn] def evaluateRow (cd : Call) (start width : Word) : May Nat := do
  let mut a := 0
  let mut b := 0
  let mut c := 0
  let mut d := 0
  let offsets : Array Nat := #[32,288,544,800,1056,1312,1568,1824]
  for i in [0:((width >>> 1) &&& 15)] do
    let pos := offsets[i]!
    let x := cd (start+32*i)
    let y := swap x 0x00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff 8
    let z := swap y 0x0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff 16
    let u := spread (z >>> 128)
    let v := spread (z &&& wide)
    a := a + dot u (cd pos) + dot v (cd (pos+128))
    b := b + dot u (cd (pos+32)) + dot v (cd (pos+160))
    c := c + dot u (cd (pos+64)) + dot v (cd (pos+192))
    d := d + dot u (cd (pos+96)) + dot v (cd (pos+224))
  return wmod a prime + (wmod b prime <<< 32) + (wmod c prime <<< 64) + (wmod d prime <<< 96)

def verifyFolds (cd : Call) : May (List Nat) := do
  let width := cd 0
  require! weq width 4 ||| weq width 8 ||| weq width 16
  let stride := 16*width
  let start := 32+128*width
  require! weq (dataSize cd) (start+5*stride)
  let a ← evaluateRow cd start width
  let b ← evaluateRow cd (start+stride) width
  let c ← evaluateRow cd (start+2*stride) width
  let d ← evaluateRow cd (start+3*stride) width
  let e ← evaluateRow cd (start+4*stride) width
  return [a,b,c,d,e]
