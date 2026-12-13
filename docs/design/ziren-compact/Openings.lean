/- Check the final WHIR openings at base-field points. The tail supplies
   14 bases, 14 folded values, then 32 coefficients in 64-bit lanes. -/
import Adder.Prelude
open Adder Adder.Prelude
set_option maxHeartbeats 450000
set_option adder.kernelSeconds 12

def limb (x i : Word) := (x >>> (64*i)) &&& 0xffffffffffffffff
def reduced (x i : Word) := wmod (limb x i) 2130706433

-- Canonical coefficients and points keep every product plus addend
-- below 4p^2. No carry reaches the next lane.
@[plain_fn] def horner (cd : Call) (x : Nat) : May Nat := do
  let mut acc := 0
  let x2 := wmulmod x x 2130706433
  let x3 := wmulmod x2 x 2130706433
  let x4 := wmulmod x2 x2 2130706433
  for i in [0:8] do
    let pos := 1792 - 128*i
    let y := acc*x4 + cd (pos+96)*x3 + cd (pos+64)*x2 + cd (pos+32)*x + cd pos
    acc := reduced y 0 + (reduced y 1 <<< 64) + (reduced y 2 <<< 128) + (reduced y 3 <<< 192)
  return limb acc 0 + (limb acc 1 <<< 32) + (limb acc 2 <<< 64) + (limb acc 3 <<< 96)

def verifyOpenings (cd : Call) : May (List Nat) := do
  require! weq (dataSize cd) 1920
  let mut ok := 1
  let slots : Array Nat := #[0,32,64,96,128,160,192,224,256,288,320,352,384,416]
  for i in [0:14] do
    let x := cd slots[i]!
    let value ← horner cd x
    ok := ok &&& wlt x 2130706433 &&& weq value (cd (448+32*i))
  require! ok
  return [1]
