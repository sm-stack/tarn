import Transcript
open Adder Adder.Prelude E4 FS
set_option maxHeartbeats 1100000
set_option maxRecDepth 32000
set_option adder.kernelSeconds 20

namespace PCS

-- Interpolate p from p(0), p(1), p(2). Half is the inverse of two.
@[plain_fn] def interpolate (a b c : Word) :=
  let quadratic := minus (mul 1065353217 (plus a c)) b
  (minus (minus b a) quadratic,quadratic)

@[plain_fn] def samples (cd : Call) (initial target : Word) : May (Nat × Nat × Nat) := do
  let mut digest := initial
  let mut claim := target
  let mut valid := 1
  for i in [0:24] do
    let pos := 64+48*i
    let a := E4.read cd pos
    let b := E4.read cd (pos+16)
    let c := E4.read cd (pos+32)
    let (linear,quadratic) := interpolate a b c
    let pair := ((cd pos >>> 128) <<< 128) ||| reverse128 linear
    let h := keccakOf cd [(digest,0,32),(pair,0,32),(reverse128 quadratic,16,16)]
    let (d,_n,x,ok) ← squeeze cd h (8+(dataSize cd &&& 31))
    valid := valid &&& ok &&& weq claim (plus a b) &&& weq x (E4.read cd (1216+16*i))
    claim := plus a (mul x (plus linear (mul x quadratic)))
    digest := d
  return (digest,claim,valid)

end PCS

-- The second reduction observes its initial claim before its first
-- polynomial. The remaining 49 rounds each absorb only 48 bytes.
def verifyReduction (cd : Call) : May (List Nat) := do
  require! weq (dataSize cd) 4032
  let (initial,target,valid) ← PCS.samples cd (cd 0) (cd 32)
  require! valid
  let mut digest := initial
  let mut claim := E4.read cd 1600
  let mut left := 0
  let mut accepted := 1
  let points : Array Nat := #[2400,2384,2368,2352,2336,2320,2304,2288,2272,2256,2240,2224,2208,2192,2176,2160,2144,2128,2112,2096,2080,2064,2048,2032,2016,2000,1984,1968,1952,1936,1920,1904,1888,1872,1856,1840,1824,1808,1792,1776,1760,1744,1728,1712,1696,1680,1664,1648,1632,1616]
  for i in [0:50] do
    let pos := 2416+32*i
    let a := E4.read cd pos
    let c := E4.read cd (pos+16)
    let b := minus (minus claim (plus a a)) c
    let pair := ((cd pos >>> 128) <<< 128) ||| reverse128 b
    let h := if i = 0 then
        keccakOf cd [(digest,0,32),(cd 1600,0,16),(pair,0,32),(cd (pos+16),0,16)]
      else keccakOf cd [(digest,0,32),(pair,0,32),(cd (pos+16),0,16)]
    let (d,n,x,ok) ← squeeze cd h (8+(dataSize cd &&& 31))
    accepted := accepted &&& ok &&& weq x (E4.read cd points[i]!)
    claim := plus a (mul x (plus b (mul x c)))
    digest := d
    left := n
  require! accepted
  return [target,claim,digest,left]
