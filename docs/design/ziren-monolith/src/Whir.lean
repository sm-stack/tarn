import Chips
import Powers
import Paths
import Lanes
open Adder Adder.Prelude E4 FS
set_option maxHeartbeats 2200000
set_option maxRecDepth 32000
set_option adder.kernelSeconds 30

namespace Whir

def ground (h : Word) := wiszero (h &&& (0xffffff07 <<< 224))

@[plain_fn] def batch (cd : Call) (seed : Word) : May (Word × Word × Word × Word) := do
  let first := keccakOf cd [(seed,0,32),(cd 81574,0,32),(cd 81606,0,32),(cd 81638,0,32),(cd 81670,0,4)]
  let next := keccakOf cd [(first,0,32),(cd 81674,0,16)]
  let (d,n,x,u) ← squeeze cd next (7+(dataSize cd &&& 3))
  let mut claim := E4.read cd 81670
  for i in [0:(6+(dataSize cd &&& 3))] do
    claim := plus (mul x claim) (E4.read cd (81654-16*i))
  let (h,_l,_discard,v) ← squeeze cd d n
  return (h,claim,x,ground next &&& u &&& v)

@[plain_fn] def step (cd : Call) (h claim i round : Word) : May (Word × Word × Word × Word) := do
  let pos := choose (wlt i 12) (60538+48*i) (81298+48*(i-12))
  let next := keccakOf cd [(h,0,32),(cd pos,0,32),(cd (pos+32),0,16),(cd (81490+4*(i+round)),0,4)]
  let (d,_n,x,ok) ← squeeze cd next (7+(dataSize cd &&& 3))
  let a := E4.read cd pos
  let b := E4.read cd (pos+16)
  let c := E4.read cd (pos+32)
  let valid := weq claim (plus (plus a a) (plus b c))
  return (d,plus a (mul x (plus b (mul x c))),x,ok &&& valid &&& ground next)

@[plain_fn] def finalDigest (cd : Call) (h : Word) : May Word := do
  let mut digest := h
  for i in [0:(5+(dataSize cd &&& 3))] do
    let p := 80786+100*i
    digest := keccakOf cd [(digest,0,32),(cd p,0,32),(cd (p+32),0,32),(cd (p+64),0,32),(cd (p+96),0,4)]
  return keccakOf cd [(digest,0,32),(cd 81286,0,12),(cd 81570,0,4)]

@[plain_fn] def paths (cd : Call) (r j idx depth : Word) : May (Word × Word) := do
  let leaves : Array Nat := #[61242,63762,67474,72850,77202]
  let hashes : Array Nat := #[84234,153354,174698,188810,199146]
  let widths : Array Nat := #[56,128,256,256,256]
  let pos := leaves[r]! + j*widths[r]!
  let start := hashes[r]! + j*32*depth*(1+wiszero r)
  let width := choose (wiszero r) 24 widths[r]!
  let node := keccakBytes cd (dataBytes cd pos (width &&& 511))
  let root ← climb cd start depth idx node
  let mut ok := weq root (cd (choose (wiszero r) 206794 (84074+32*r)))
  if r = 0 then
    let leaf := keccakBytes cd (dataBytes cd (pos+24) 32)
    let second ← climb cd (start+768) depth idx leaf
    ok := ok &&& weq second (cd 206762)
  return (pos,ok)

-- The first two stripes hold seven pairs of base field elements.
@[plain_fn] def initialRow (cd : Call) (pos x lam : Word) : May Word := do
  let mut value := 0
  for j in [0:(7+(dataSize cd &&& 3))] do
    let pair := E4.read cd (pos+8*(6-j))
    let a := pair &&& 0xffffffff
    let b := (pair >>> 32) &&& 0xffffffff
    value := plus (mul value lam) (plus a (mul x (minus b a)))
  return value

-- The coefficients occupy little-endian extension slots, low degree first.
@[plain_fn] def horner (s : Array Nat) (x : Word) : May Nat := do
  let mut acc := 0
  let x2 := wmulmod x x prime
  let x3 := wmulmod x2 x prime
  let x4 := wmulmod x2 x2 prime
  for i in [0:(8+(s.size &&& 1))] do
    let p := 550-4*i
    let a := s[p+0]!
    let b := s[p+1]!
    let c := s[p+2]!
    let d := s[p+3]!
    acc := Lanes.normalize (acc*x4 + d*x3 + c*x2 + b*x + a)
  return Lanes.compact acc

@[plain_fn] def query (cd : Call) (input : Array Nat) (r h n dst lam : Word) : May (Array Nat) := do
  let logs : Array Nat := #[24,23,21,19,17]
  let queries : Array Nat := #[45,29,21,17,14]
  let depth := logs[r]!
  let q := queries[r]!
  let mut s := input
  let mut digest := h
  let mut valid := 1
  let mut left := 7
  for j in [0:(q &&& 63)] do
    if left = 0 then
      digest := keccak cd [digest]
      left := 8
    let idx := reverse128 ((digest <<< (32*(8-left))) >>> 128) &&& ((1 <<< depth)-1)
    left := left-1
    let x := power idx (24-depth)
    let (pos,ok) ← paths cd r j idx depth
    valid := valid &&& ok
    let mut value := 0
    if r = 0 then
      let v ← initialRow cd pos s[0]! lam
      value := v
    else
      for k in [0:(((1 <<< n) * (1-wiszero r)) &&& 31)] do
        value := plus value (mul s[450+k]! (E4.read cd (pos+16*k)))
    for _ in [0:(weq r 4)] do
      let expected ← horner s x
      valid := valid &&& weq value expected
    -- The terminal round has no following combination. Park its bases
    -- after the values, away from the 16 live folding weights.
    s[choose (weq r 4) 500 dst+j] := x
    s[470+j] := value
  s[515] := digest
  s[516] := left
  s[517] := valid
  return s

-- Slots 0..15 store folding randomness. The initial point starts at 16,
-- eight OOD points at 40, and the four sets of bases and powers at 210.
-- Slots 450..465 are scratch space for the current folding basis.
@[plain_fn] def rounds (cd : Call) (input : Array Nat) (h initial lam : Word) : May (Array Nat) := do
  let mut s := input
  let folds : Array Nat := #[1,3,4,4,4]
  let queries : Array Nat := #[45,29,21,17,14]
  let mut digest := h
  let mut claim := initial
  let mut valid := 1
  let mut folded := 0
  let mut dst := 210
  for r in [0:(5+(dataSize cd &&& 3))] do
    let start := folded
    let n := folds[r]!
    let q := queries[r]!
    for _ in [0:(n &&& 7)] do
      let (d,v,x,ok) ← step cd digest claim folded r
      digest := d
      claim := v
      valid := valid &&& ok
      s[folded] := x
      folded := folded+1
    let ood := 61114+32*r
    if r = 4 then
      let d ← finalDigest cd digest
      digest := d
    for _ in [0:(wlt r 4)] do
      digest := keccak cd [digest,cd (84106+32*r)]
      for j in [0:(2+(dataSize cd &&& 3))] do
        let mut left := 8
        for i in [0:((21-folded) &&& 31)] do
          let (d,l,x,ok) ← squeeze cd digest left
          digest := d
          left := l
          valid := valid &&& ok
          s[40+42*r+21*j+i] := x
        digest := choose (wiszero j) (keccakOf cd [(digest,0,32),(cd ood,0,16)])
          (keccakOf cd [(digest,0,32),(cd (ood+16),0,16),(cd (81490+4*(r+folded)),0,4)])
    valid := valid &&& ground digest
    let weights ← basis s 450 start n
    s := weights
    let checked ← query cd s r digest n dst lam
    s := checked
    digest := s[515]!
    let left := s[516]!
    valid := valid &&& s[517]!
    for _ in [0:(wlt r 4)] do
      let (next,_l,x,ok) ← squeeze cd digest left
      digest := next
      valid := valid &&& ok
      let mut coeff := 1
      s[468] := E4.read cd ood
      s[469] := E4.read cd (ood+16)
      for k in [0:((q+2) &&& 63)] do
        coeff := mul coeff x
        claim := plus claim (mul s[468+k]! coeff)
        s[dst+q+k] := coeff
      dst := dst+2*q+2
  s[520] := valid
  s[521] := claim
  return s

@[plain_fn] def affine (cd : Call) (s : Array Nat) (pos scale k : Word) : May Word := do
  let mut factor := scale
  for i in [0:(k &&& 31)] do
    let x := s[pos+i]!
    let y := s[16-k+i]!
    factor := mul factor (plus (minus 1 y) (mul x (minus (plus y y) 1)))
  let mut v := zeros 32
  for i in [0:(32+(dataSize cd &&& 3))] do
    v[i] := E4.read cd (80786+16*i)
  for i in [0:(5+(dataSize cd &&& 3))] do
    let t := s[pos+k+i]!
    for j in [0:((16 >>> i) &&& 31)] do
      let a := v[2*j]!
      v[j] := plus a (mul t (minus v[2*j+1]! a))
  return mul factor v[0]!

@[plain_fn] def mono (s : Array Nat) (dst q k : Word) : May Word := do
  let mut total := 0
  for j in [0:(q &&& 63)] do
    let mut x := s[dst+j]!
    let mut factor := s[dst+q+2+j]!
    for i in [0:(k &&& 15)] do
      let r := s[16-k+i]!
      let shifted := Lanes.spread r * (x + (prime-1))
      factor := mul factor (Lanes.compact (shifted + 1))
      x := wmulmod x x prime
    let value ← horner s x
    total := plus total (mul factor value)
  return total

@[plain_fn] def aggregate (cd : Call) (s : Array Nat) : May Nat := do
  let initial ← affine cd s 16 1 16
  let mut total := initial
  let queries : Array Nat := #[45,29,21,17]
  let ks : Array Nat := #[15,12,8,4]
  let mut dst := 210
  for r in [0:(4+(dataSize cd &&& 3))] do
    let q := queries[r]!
    let k := ks[r]!
    let a ← affine cd s (40+42*r) s[dst+q]! k
    let b ← affine cd s (61+42*r) s[dst+q+1]! k
    let c ← mono s dst q k
    total := plus total (plus (plus a b) c)
    dst := dst+2*q+2
  return weq total s[521]!
end Whir
