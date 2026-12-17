import Draw
import Selectors
open Adder.Surface Ziren
open scoped Adder.Surface.WordOps
open Adder (choose weq wlt wiszero wdiv)
open E4 FS
set_option maxRecDepth 32000

-- A selector holds two opening indices, the chip, and a tag for a
-- plain, negative, negative sum, two-term or five-term interaction.
def interaction (state : Array Nat) (s : Nat) : View Nat := View.withCall <| adder_do
  unchecked do
    let pos := chipStart+16*(s &&& 1023)
    let x := E4.read pos
    let tag := (s >>> 23) &&& 3 -- low two bits of the tag
    let wideRow := (s >>> 25) &&& 1
    let mut value := x
    if (wideRow ||| weq tag 3) == 1 then
      let off := chipStart+16*((s >>> 10) &&& 1023)
      let base := state[Bus.enabled ((s >>> 20) &&& 7)]
      value := plus base (plus (mul state[Bus.first 1] x) (mul state[Bus.second 1] (E4.read off)))
      if wideRow == 1 then
        value := plus value (mul state[Bus.first 2] (E4.read (off+16)))
        value := plus value (mul state[Bus.second 2] (E4.read (off+32)))
        value := plus value (mul state[Bus.second 3] (E4.read (off+48)))
    else
      if tag == 2 then
        value := plus (plus x (E4.read (pos+16))) (plus (E4.read (pos+32)) (E4.read (pos+48)))
      if tag == 0 then
        value := x
      else
        value := minus 0 value
    return value

-- Generate the two three-coordinate bases and, later, the jagged tensor.
def basis (input : Array Nat) (dst point n : Nat) : View (Array Nat) := adder_do
  unchecked do
    let mut s := input
    s[dst] := 1
    for i in [0:n] do
      let step := 1 <<< i
      for j in [0:(step &&& 1023)] do
        let x := s[point+i]
        let a := s[dst+j]
        let b := mul x a
        s[dst+j] := minus a b
        s[dst+j+step] := b
    return s

def enable (z mask : Nat) : View Nat := View.withCall <| adder_do
  let mut v := 1
  for i in [0:21] do
    let x := E4.read (tracePoint+16*i)
    let bit := (mask >>> i) &&& 1
    let y := choose bit x (minus 1 x)
    v := plus (mul v y) (x*(1-bit))
  return plus z (mul (minus 1 z) v)

-- Compute all interactions before overwriting any of their input registers.
def bus (input : Array Nat) : View (Array Nat) := View.withCall <| adder_do
  unchecked do
    let mut s := input
    let masks := 8917849243776990261243265692976
    for j in [0:7] do
      let v ← enable (plus s[Bus.first 0] s[Bus.second 0]) ((masks >>> (16*j)) &&& 65535)
      s[Bus.enabled j] := v
    for j in [0:108] do
      let w := busRows[j >>> 3] >>> (26*(j &&& 7))
      let v ← interaction s w
      s[Bus.interactions j] := v
    let starts : Array Nat := #[0,1,2,3,5,7,20,21,38,57,62]
    let dests : Array Nat := #[1,3,5,7,33,36,53,55,78,98,104]
    let sizes : Array Nat := #[1,1,1,2,2,13,1,17,19,5,45]
    for i in [0:11] do
      for j in [0:(sizes[i] &&& 63)] do
        s[dests[i]+j] := s[Bus.interactions starts[i]+j]
    for j in [0:6] do
      s[Endpoint.pointA 0+j] := E4.read (33334+16*j)
    let a ← basis s (Endpoint.basisA 0) (Endpoint.pointA 0) 3
    let b ← basis a (Endpoint.basisB 0) (Endpoint.pointB 0) 3
    -- Restore the fixed program root for the endpoint checks.
    let mut output := b
    output[Bus.root] := programRoot
    return output

def endpoints (s : Array Nat) (plane : Nat) : View Nat := View.withCall <| adder_do
  unchecked do
    let rows : Array Nat := #[0x40403d3d3b393735,
      0x5452504e46464343,
      0x5f5f5c5c59595656,
      0x808080869666462,
      0x808080808080808,
      0x7c7a787608080808,
      0x8c8a88868482807e,
      0x2d2a27249492908e,
      0x42413f3e3c3a3805,
      0x5553514f25474544,
      0x22605e5d5b5a5857,
      0x652e2b2903682663,
      0x71706f6e6d6c6b6a,
      0x7d7b797775747372,
      0x8d8b89878583817f,
      0x2f2c28210793918f]
    let mut lo := 0
    for i in [0:8] do
      let indices := rows[8*plane+i]
      let mut acc := 0
      for j in [0:8] do
        let slot := (indices >>> (8*j)) &&& 255
        acc := plus acc (mul s[slot] s[Endpoint.basisA j])
      lo := plus lo (mul s[Endpoint.basisB i] acc)
    let a := choose plane s[Endpoint.secondValue] s[Endpoint.common]
    let b := choose plane s[Endpoint.firstValue] s[Endpoint.common]
    let u := mul (minus a plane) s[Endpoint.basisA 0]
    let v := mul (minus b plane) s[Endpoint.basisA 1]
    let hi := plus plane (mul (plus u v) s[Endpoint.basisB 0])
    return weq (plus lo (mul (E4.read 33430) (minus hi lo))) s[Bus.claims plane]

-- Hash consecutive 100-byte blocks wholly inside a single chip vector.
def chipBlocks (seed start count : Nat) : View Nat := View.withCall <| adder_do
  let mut h := seed
  for i in [0:count] do
    let p := start+100*i
    h ← View.keccakPacked [(h,0,32),(loadWord p,0,32),(loadWord (p+32),0,32),(loadWord (p+64),0,32),(loadWord (p+96),0,4)]
  return h

-- Both streams contain seven chips, each with two LE32 length prefixes.
-- Only the twelve blocks containing a header need to join byte ranges.
def observeChips (initial jagged : Nat) : View Nat := View.withCall <| adder_do
  let v0 := choose jagged 46298 35670
  let v1 := choose jagged 46938 35478
  let v2 := choose jagged 47570 37078
  let v3 := choose jagged 48210 36310
  let v4 := choose jagged 49418 37734
  let v5 := choose jagged 49610 37718
  let v6 := choose jagged 50066 38054
  let v7 := choose jagged 50130 37926
  let v8 := choose jagged 50698 43350
  let v9 := choose jagged 51482 38118
  let v10 := choose jagged 57154 44150
  let v11 := choose jagged 57314 44134
  let v12 := choose jagged 57770 44390
  let v13 := choose jagged 57898 44310
  let mut h := initial
  h ← View.keccakPacked [(h,0,32), (0x07000000 <<< 224,0,4), (0x28000000 <<< 224,0,4), (loadWord v0,0,32), (loadWord (v0+32),0,32), (loadWord (v0+64),0,28)]
  h ← chipBlocks h (v0+92) 5
  h ← View.keccakPacked [(h,0,32), (loadWord (v0+592),0,32), (loadWord (v0+624),0,16), (0x0c000000 <<< 224,0,4), (loadWord v1,0,32), (loadWord (v1+32),0,16)]
  h ← chipBlocks h (v1+48) 1
  h ← View.keccakPacked [(h,0,32), (loadWord (v1+148),0,32), (loadWord (v1+180),0,12), (0x28000000 <<< 224,0,4), (loadWord v2,0,32), (loadWord (v2+32),0,20)]
  h ← chipBlocks h (v2+52) 5
  h ← View.keccakPacked [(h,0,32), (loadWord (v2+552),0,32), (loadWord (v2+584),0,32), (loadWord (v2+616),0,24), (0x30000000 <<< 224,0,4), (loadWord v3,0,8)]
  h ← chipBlocks h (v3+8) 7
  h ← View.keccakPacked [(h,0,32), (loadWord (v3+708),0,32), (loadWord (v3+740),0,28), (0x0c000000 <<< 224,0,4), (loadWord v4,0,32), (loadWord (v4+32),0,4)]
  h ← chipBlocks h (v4+36) 1
  h ← View.keccakPacked [(h,0,32), (loadWord (v4+136),0,32), (loadWord (v4+168),0,24), (0x01000000 <<< 224,0,4), (loadWord v5,0,16), (0x04000000 <<< 224,0,4), (loadWord v6,0,20)]
  h ← View.keccakPacked [(h,0,32), (loadWord (v6+20),0,32), (loadWord (v6+52),0,12), (0x08000000 <<< 224,0,4), (loadWord v7,0,32), (loadWord (v7+32),0,20)]
  h ← View.keccakPacked [(h,0,32), (loadWord (v7+52),0,32), (loadWord (v7+84),0,32), (loadWord (v7+116),0,12), (0x31000000 <<< 224,0,4), (loadWord v8,0,20)]
  h ← chipBlocks h (v8+20) 7
  h ← View.keccakPacked [(h,0,32), (loadWord (v8+720),0,32), (loadWord (v8+752),0,32), (0x47010000 <<< 224,0,4), (loadWord v9,0,32)]
  h ← chipBlocks h (v9+32) 52
  h ← View.keccakPacked [(h,0,32), (0x0a000000 <<< 224,0,4), (loadWord v10,0,32), (loadWord (v10+32),0,32), (loadWord (v10+64),0,32)]
  h ← View.keccakPacked [(h,0,32), (loadWord (v10+96),0,32), (loadWord (v10+128),0,32), (0x01000000 <<< 224,0,4), (loadWord v11,0,16), (0x08000000 <<< 224,0,4), (loadWord v12,0,12)]
  h ← chipBlocks h (v12+12) 1
  h ← View.keccakPacked [(h,0,32), (loadWord (v12+112),0,16), (0x05000000 <<< 224,0,4), (loadWord v13,0,32), (loadWord (v13+32),0,32), (loadWord (v13+64),0,16)]
  return h

def combine (x y : Nat) : View Nat := View.withCall <| adder_do
  unchecked do
    let sizes : Array Nat := #[52,88,13,12,376,11,13]
    let mut value := 0
    let mut start := chipStart
    for i in [0:7] do
      let n := sizes[i]
      let mut acc := 0
      for j in [0:((n >>> 1) &&& 255)] do
        let (a,b) := reversePair (loadWord (start+16*(n-2)-32*j))
        acc := mul x (plus acc b)
        acc := mul x (plus acc a)
      if (n &&& 1) == 1 then
        acc := mul x (plus acc (E4.read start))
      value := plus (mul value y) acc
      start := start+16*n
    return weq value (E4.read combinedClaim)
