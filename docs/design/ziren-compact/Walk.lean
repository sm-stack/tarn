import Extension
import Monomials
open Adder Adder.Prelude E4
set_option maxHeartbeats 1100000
set_option maxRecDepth 32000
set_option adder.kernelSeconds 18

-- The first basis index is common to a whole bucket. Seven
-- remaining selectors fit in a word, with ten bits for the weight
-- and eight for each of the other three indices.
@[plain_fn] def bucket (cd : Call) (start count : Word) : May Nat := do
  let mut ac := 0
  let mut bd := 0
  let mut both := 0
  for j in [0:(count &&& 127)] do
    let i := start+j
    let row := monomials[wdiv i 7]! >>> (34*wmod i 7)
    let x := cd (32*(row &&& 1023))
    let u := cd (20672+32*((row >>> 10) &&& 255))
    let v := cd (26304+32*((row >>> 18) &&& 255))
    let w := cd (30656+32*((row >>> 26) &&& 255))
    let (a,b) := splitPair (mul x u)
    let (c,d) := splitPair (mul v w)
    let modulus := 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffd
    ac := ac + wmulmod a c modulus
    bd := bd + wmulmod b d modulus
    both := both + wmulmod (a+b) (c+d) modulus
  let cross := both-ac-bd
  let z0 := wmod ((ac &&& wide) + 3 * (bd >>> 128)) prime
  let z1 := wmod (cross &&& wide) prime
  let z2 := wmod ((ac >>> 128) + (bd &&& wide)) prime
  let z3 := wmod (cross >>> 128) prime
  return z0 + (z1 <<< 32) + (z2 <<< 64) + (z3 <<< 96)

-- Every supported row boundary is a multiple of sixteen and below
-- 2^24. Factor the ten common complements out of the sum.
@[plain_fn] def common (cd : Call) (acc : Word) : May (Nat × Nat) := do
  let start := minus 1 (E4.read cd 33216)
  let mut result := mul acc start
  for j in [0:((9+(dataSize cd &&& 31)) &&& 31)] do
    result := mul result (minus 1 (E4.read cd (33232+16*j)))
  return (result,start)

def verifyWalk (cd : Call) : May (List Nat) := do
  require! weq (dataSize cd) 33376
  let mut acc := 0
  let mut pos := 0
  for i in [0:((49+(dataSize cd &&& 31)) &&& 127)] do
    let n := bucketSizes[i]!
    let term ← bucket cd pos n
    acc := plus acc (mul term (cd (18880+32*i)))
    pos := pos+n
  let (result,start) ← common cd acc
  return [result,start]
