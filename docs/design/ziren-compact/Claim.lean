import Extension
open Adder Adder.Prelude E4
set_option maxHeartbeats 850000
set_option maxRecDepth 32000
set_option adder.kernelSeconds 18

-- Update the WHIR claim using two OOD openings and the following
-- query values. The second half of the frame holds positive powers.
def verifyClaim (cd : Call) : May (List Nat) := do
  let n := cd 32
  require! weq n 47 ||| weq n 31 ||| weq n 23 ||| weq n 19
  require! weq (dataSize cd) (64+64*n)
  let mut ac := 0
  let mut bd := 0
  let mut both := 0
  for i in [0:(n &&& 63)] do
    let (a,b) := splitPair (cd (64+32*i))
    let (c,d) := splitPair (cd (64+32*n+32*i))
    let modulus := 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffd
    ac := ac + wmulmod a c modulus
    bd := bd + wmulmod b d modulus
    both := both + wmulmod (a+b) (c+d) modulus
  let cross := both-ac-bd
  let z0 := wmod ((ac &&& wide) + 3 * (bd >>> 128)) prime
  let z1 := wmod (cross &&& wide) prime
  let z2 := wmod ((ac >>> 128) + (bd &&& wide)) prime
  let z3 := wmod (cross >>> 128) prime
  let increment := z0 + (z1 <<< 32) + (z2 <<< 64) + (z3 <<< 96)
  return [plus (cd 0) increment]
