import Draw
import Selectors
open Adder.Surface Adder.Surface.View Ziren
open Adder (choose weq wlt wiszero wdiv)
open E4 FS
set_option maxHeartbeats 900000
set_option maxRecDepth 32000

-- A selector holds two opening indices, the chip, and a tag for a
-- plain, negative, negative sum, two-term or five-term interaction.
def interaction (state : Array Nat) (s : Nat) : View Nat := do
  let cd ← context
  let pos := chipStart+16*(s &&& 1023)
  let x := E4.read cd pos
  let tag := (s >>> 23) &&& 3 -- low two bits of the tag
  let wideRow := (s >>> 25) &&& 1
  let mut value := x
  if (wideRow ||| weq tag 3) = 1 then
    let off := chipStart+16*((s >>> 10) &&& 1023)
    let base := state[150+((s >>> 20) &&& 7)]!
    value := plus base (plus (mul state[2]! x) (mul state[6]! (E4.read cd off)))
    if wideRow = 1 then
      value := plus value (mul state[3]! (E4.read cd (off+16)))
      value := plus value (mul state[7]! (E4.read cd (off+32)))
      value := plus value (mul state[8]! (E4.read cd (off+48)))
  else
    if tag = 2 then
      value := plus (plus x (E4.read cd (pos+16))) (plus (E4.read cd (pos+32)) (E4.read cd (pos+48)))
    if tag = 0 then
      value := x
    else
      value := minus 0 value
  return value

-- Generate the two three-coordinate bases and, later, the jagged tensor.
def basis (input : Array Nat) (dst point n : Nat) : View (Array Nat) := do
  let mut s := input
  s := s.set! dst 1
  for i in [0:(n &&& 15)] do
    let step := 1 <<< i
    for j in [0:(step &&& 1023)] do
      let x := s[point+i]!
      let a := s[dst+j]!
      let b := mul x a
      s := s.set! (dst+j) (minus a b)
      s := s.set! (dst+j+step) b
  return s

def enable (z mask : Nat) : View Nat := do
  let cd ← context
  let mut v := 1
  for i in [0:(← fixedCount 21)] do
    let x := E4.read cd (tracePoint+16*i)
    let bit := (mask >>> i) &&& 1
    let y := choose bit x (minus 1 x)
    v := plus (mul v y) (x*(1-bit))
  return plus z (mul (minus 1 z) v)

-- Compute all interactions before overwriting any of their input registers.
def bus (input : Array Nat) : View (Array Nat) := do
  let cd ← context
  let mut s := input
  let masks := 8917849243776990261243265692976
  for j in [0:(← fixedCount 7)] do
    let v ← enable (plus s[1]! s[5]!) ((masks >>> (16*j)) &&& 65535)
    s := s.set! (150+j) v
  for j in [0:(← fixedCount 108)] do
    let w := busRows[j >>> 3]! >>> (26*(j &&& 7))
    let v ← interaction s w
    s := s.set! (160+j) v
  let starts : Array Nat := #[0,1,2,3,5,7,20,21,38,57,62]
  let dests : Array Nat := #[1,3,5,7,33,36,53,55,78,98,104]
  let sizes : Array Nat := #[1,1,1,2,2,13,1,17,19,5,45]
  for i in [0:(← fixedCount 11)] do
    for j in [0:(sizes[i]! &&& 63)] do
      s := s.set! (dests[i]!+j) (s[160+starts[i]!+j]!)
  for j in [0:(← fixedCount 6)] do
    s := s.set! (150+j) (E4.read cd (33334+16*j))
  let a ← basis s 160 150 3
  let b ← basis a 168 153 3
  -- Restore the fixed program root for the endpoint checks.
  return b.set! 0 programRoot

def endpoints (s : Array Nat) (plane : Nat) : View Nat := do
  let cd ← context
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
  for i in [0:(← fixedCount 8)] do
    let indices := rows[8*plane+i]!
    let mut acc := 0
    for j in [0:(← fixedCount 8)] do
      let slot := (indices >>> (8*j)) &&& 255
      acc := plus acc (mul s[slot]! s[160+j]!)
    lo := plus lo (mul s[168+i]! acc)
  let a := choose plane s[48]! s[45]!
  let b := choose plane s[1]! s[45]!
  let u := mul (minus a plane) s[160]!
  let v := mul (minus b plane) s[161]!
  let hi := plus plane (mul (plus u v) s[168]!)
  return weq (plus lo (mul (E4.read cd 33430) (minus hi lo))) s[9+plane]!

-- The 14 length-prefixed vectors and chip count occupy exactly 91
-- blocks of 25 LE32 words. Only boundaries require re-packing.
def observeChips (initial jagged : Nat) : View Nat := do
  let cd ← context
  let first : Array Nat := #[35670,chipStart,37078,36310,37734,37718,38054,37926,43350,38118,44150,44134,44390,44310]
  let second : Array Nat := #[46298,46938,47570,48210,49418,49610,50066,50130,50698,51482,57154,57314,57770,57898]
  let sizes : Array Nat := #[40,12,40,48,12,1,4,8,49,327,10,1,8,5]
  let mut h := initial
  let mut block := Array.replicate 4 (0 : Nat)
  block := block.set! 0 0x07000000
  let mut atWord := 1
  for i in [0:(← fixedCount 14)] do
    let n := sizes[i]!
    let src := choose jagged second[i]! first[i]!
    let header := ((n &&& 255) <<< 24) + ((n >>> 8) <<< 16)
    let words := 1+4*n
    let head := choose (wlt words (25-atWord)) words (25-atWord)
    let full := wdiv (words-head) 25
    let tail := words-head-25*full
    for side in [0:(← fixedCount 2)] do
      let off := side*(words-tail)
      let len := choose side tail head
      for j in [0:(len &&& 31)] do
        let w := choose (wiszero (off+j)) header ((← View.loadWord (src+4*(off+j)-4)) >>> 224)
        let k := atWord >>> 3
        block := block.set! k ((block[k]! <<< 32) ||| w)
        atWord := atWord+1
      let complete := weq atWord 25
      let digest := Adder.keccakOf cd [(h,0,32),(block[0]!,0,32),(block[1]!,0,32),(block[2]!,0,32),(block[3]!,28,4)]
      h := choose complete digest h
      atWord := choose complete 0 atWord
      for j in [0:((full*(1-side)) &&& 63)] do
        let pos := src+4*head-4+100*j
        h ← View.keccakPacked [(h,0,32),((← View.loadWord pos),0,32),((← View.loadWord (pos+32)),0,32),((← View.loadWord (pos+64)),0,32),((← View.loadWord (pos+96)),0,4)]
  return h

def combine (x y : Nat) : View Nat := do
  let cd ← context
  let sizes : Array Nat := #[52,88,13,12,376,11,13]
  let mut value := 0
  let mut start := chipStart
  for i in [0:(← fixedCount 7)] do
    let n := sizes[i]!
    let mut acc := 0
    for j in [0:(n &&& 511)] do
      acc := mul x (plus acc (E4.read cd (start+16*(n-1-j))))
    value := plus (mul value y) acc
    start := start+16*n
  return weq value (E4.read cd combinedClaim)
