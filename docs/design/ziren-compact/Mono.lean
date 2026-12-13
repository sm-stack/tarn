import Extension
open Adder Adder.Prelude E4
set_option maxHeartbeats 1250000
set_option maxRecDepth 32000
set_option adder.kernelSeconds 25

def dot (a b : Word) := wmod ((a*b) >>> 192) prime

-- The top limb is a complete four-term dot product below 4p².
def cubic (cd : Call) (atByte x : Word) :=
  let y := wmulmod x x prime
  let weights := wmulmod y x prime + (y <<< 64) + (x <<< 128) + (1 <<< 192)
  let a := dot (cd atByte) weights
  let b := dot (cd (atByte+32)) weights
  let c := dot (cd (atByte+64)) weights
  let d := dot (cd (atByte+96)) weights
  (a + (b <<< 32) + (c <<< 64) + (d <<< 96),y)

-- Start at the first pair. For 15 coordinates the final pair has
-- s=0 and its input is squared only once.
@[plain_fn] def factors (cd : Call) (k base : Word) : May (Nat × Nat) := do
  let (first,y) := cubic cd 64 base
  let mut x := y
  let mut factor := first
  for i in [0:((k-1) &&& 7)] do
    let (value,next) := cubic cd (192+128*i) (wmulmod x x prime)
    factor := mul factor value
    x := next
  return (factor,choose (weq k 8) x (wmulmod x x prime))

def limb (x i : Word) := (x >>> (64*i)) &&& 0xffffffffffffffff
def reduced (x i : Word) := wmod (limb x i) 2130706433

-- Canonical coefficients and points keep every product plus addend
-- below 4p^2. No carry reaches the next lane.
@[plain_fn] def horner (cd : Call) (x : Word) : May Nat := do
  let mut acc := 0
  let x2 := wmulmod x x 2130706433
  let x3 := wmulmod x2 x 2130706433
  let x4 := wmulmod x2 x2 2130706433
  for i in [0:(8+(dataSize cd &&& 31))] do
    let pos := 1984 - 128*i
    let y := acc*x4 + cd (pos+96)*x3 + cd (pos+64)*x2 + cd (pos+32)*x + cd pos
    acc := reduced y 0 + (reduced y 1 <<< 64) + (reduced y 2 <<< 128) + (wmod (y >>> 192) prime <<< 192)
  return limb acc 0 + (limb acc 1 <<< 32) + (limb acc 2 <<< 64) + ((acc >>> 192) <<< 96)

-- Fixed regions for the transposed pairs and wide polynomial,
-- followed by one round of domain points and corresponding powers.
def verifyMono (cd : Call) : May (List Nat) := do
  let ks : Array Nat := #[8,6,4,2]
  let k := ks[cd 0]!
  let n := cd 32
  require! wlt (cd 0) 4
  require! weq n 45 ||| weq n 29 ||| weq n 21 ||| weq n 17
  require! weq (dataSize cd) (2112+64*n)
  let mut total := 0
  for i in [0:(n &&& 63)] do
    let (factor,x) ← factors cd k (cd (2112+32*i))
    let value ← horner cd x
    total := plus total (mul (cd (2112+32*n+32*i)) (mul factor value))
  return [total]
