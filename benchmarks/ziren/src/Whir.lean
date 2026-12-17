import Chips
import Powers
import Paths
import Lanes
set_option adder.coreOnly true
open Adder.Surface Adder.Surface.View Ziren
open scoped Adder.Surface.WordOps
open Adder (choose weq wlt wiszero wmod keccakOf dataBytes)
open E4 FS
set_option maxRecDepth 32000

namespace Whir

@[adder_pure] def ground (h : Nat) := wiszero (h &&& (0xffffff07 <<< 224))

def batch (seed : Nat) : View (Nat × Nat × Nat × Nat) := adder_do
  let cd ← context
  let first ← View.keccakPacked [(seed,0,32),((← View.loadWord batchStart),0,32),((← View.loadWord 81606),0,32),((← View.loadWord 81638),0,32),((← View.loadWord 81670),0,4)]
  let next ← View.keccakPacked [(first,0,32),((← View.loadWord 81674),0,16)]
  let (d,n,x,u) ← squeeze next 7
  let mut claim := E4.read cd 81670
  for i in [0:6] do
    claim := plus (mul x claim) (E4.read cd (81654-16*i))
  let (h,_l,_discard,v) ← squeeze d n
  return (h,claim,x,ground next &&& u &&& v)

def step (h claim i round : Nat) : View (Nat × Nat × Nat × Nat) := adder_do
  let cd ← context
  let pos := choose (wlt i 12) (60538+48*i) (81298+48*(i-12))
  let next ← View.keccakPacked [(h,0,32),((← View.loadWord pos),0,32),((← View.loadWord (pos+32)),0,16),((← View.loadWord (81490+4*(i+round))),0,4)]
  let (d,_n,x,ok) ← squeeze next 7
  let a := E4.read cd pos
  let b := E4.read cd (pos+16)
  let c := E4.read cd (pos+32)
  let valid := weq claim (plus (plus a a) (plus b c))
  return (d,plus a (mul x (plus b (mul x c))),x,ok &&& valid &&& ground next)

def finalDigest (h : Nat) : View Nat := adder_do
  let mut digest := h
  for i in [0:5] do
    let p := finalCoeffs+100*i
    digest ← View.keccakPacked [(digest,0,32),((← View.loadWord p),0,32),((← View.loadWord (p+32)),0,32),((← View.loadWord (p+64)),0,32),((← View.loadWord (p+96)),0,4)]
  View.keccakPacked [(digest,0,32),((← View.loadWord 81286),0,12),((← View.loadWord 81570),0,4)]

def paths (r j idx depth : Nat) : View (Nat × Nat) := adder_do
  unchecked do
    let cd ← context
    let leaves : Array Nat := #[61242,63762,67474,72850,77202]
    let hashes : Array Nat := #[84234,153354,174698,188810,199146]
    let widths : Array Nat := #[56,128,256,256,256]
    let pos := leaves[r] + j*widths[r]
    let start := hashes[r] + j*32*depth*(1+wiszero r)
    let width := choose (wiszero r) 24 widths[r]
    let node := Adder.keccakBytes cd (dataBytes cd pos (width &&& 511))
    let root ← climb start depth idx node
    let mut ok := weq root (← View.loadWord (choose (wiszero r) fixedRoot (84074+32*r)))
    if r == 0 then
      let leaf := Adder.keccakBytes cd (dataBytes cd (pos+24) 32)
      let second ← climb (start+768) depth idx leaf
      ok := ok &&& weq second (← View.loadWord traceRoot)
    return (pos,ok)

-- The first two stripes hold seven pairs of base field elements.
def initialRow (pos x lam : Nat) : View Nat := adder_do
  let mut value := 0
  for j in [0:7] do
    let pair ← ByteSwap.le64 (pos+8*(6-j))
    let a := pair &&& 0xffffffff
    let b := (pair >>> 32) &&& 0xffffffff
    value := E4.add (mul value lam) (E4.add a (mul x (E4.sub b a)))
  return value

-- The coefficients occupy little-endian extension slots, low degree first.
def horner (s : Array Nat) (x : Nat) : View Nat := adder_do
  unchecked do
    let mut acc := 0
    let x2 := mulmod x x prime
    let x3 := mulmod x2 x prime
    let x4 := mulmod x2 x2 prime
    for i in [0:8] do
      let p := Query.coeff 28-4*i
      let a := s[p+0]
      let b := s[p+1]
      let c := s[p+2]
      let d := s[p+3]
      acc := Lanes.normalize (acc*x4 + d*x3 + c*x2 + b*x + a)
    return Lanes.pack acc

-- Rows of multiplication by a + bX + cX² + dX³, with X⁴ = 3.
-- Reduce wrapped coefficients now so every matrix entry is below p.
@[adder_pure] def row (a b c d : Nat) := a + (b <<< 64) + (c <<< 128) + (d <<< 192)

@[plain_fn] def matrix (q : Nat) :=
  let a := q &&& 0xffffffff
  let b := (q >>> 32) &&& 0xffffffff
  let c := (q >>> 64) &&& 0xffffffff
  let d := q >>> 96
  let t := wmod (3*b) prime
  let u := wmod (3*c) prime
  let v := wmod (3*d) prime
  let r3 := row d c b a
  let r2 := (r3 >>> 64) + (v <<< 192)
  let r1 := (r2 >>> 64) + (u <<< 192)
  ((r1 >>> 64) + (t <<< 192),r1,r2,r3)

-- Swapping bytes within each 32-bit field leaves the fields in reverse
-- lane order. The top lane of the word product is then the dot product:
-- no lower lane can carry since 4*(p-1)^2 < 2^64.
@[adder_pure] def spread (x : Nat) :=
  let (a,b) := splitPair x
  a ||| (b <<< 64)
@[adder_pure] def dot (x y : Nat) := (x*y) >>> 192

@[plain_fn] def unpackPair (x : Nat) :=
  let y := swap x 0x00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff 8
  let z := swap y 0x0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff 16
  (spread (z >>> 128),spread (z &&& wide))

def foldRow (weights : Array Nat) (start width : Nat) : View Nat := adder_do
  unchecked do
    let mut a := 0
    let mut b := 0
    let mut c := 0
    let mut d := 0
    for i in [0:(width >>> 1)] do
      let pos := Query.matrix (8*i)
      let x ← View.loadWord (start+32*i)
      let (u,v) := unpackPair x
      a := a + dot u weights[pos+0] + dot v weights[pos+4]
      b := b + dot u weights[pos+1] + dot v weights[pos+5]
      c := c + dot u weights[pos+2] + dot v weights[pos+6]
      d := d + dot u weights[pos+3] + dot v weights[pos+7]
    return wmod a prime + (wmod b prime <<< 32) + (wmod c prime <<< 64) + (wmod d prime <<< 96)

def queryRow (s : Array Nat) (r pos lam width : Nat) : View Nat := adder_do
  unchecked do
    let mut value := 0
    if r == 0 then
      let v ← initialRow pos s[Query.fold 0] lam
      value := v
    else
      let v ← foldRow s pos width
      value := v
    return value

def query (input : Array Nat) (r h n dst lam : Nat) : View (Array Nat) := adder_do
  unchecked do
    let cd ← context
    let logs : Array Nat := #[24,23,21,19,17]
    let queries : Array Nat := #[45,29,21,17,14]
    let depth := logs[r]
    let q := queries[r]
    let mut s := input
    -- Expand each weight into four words in place, backwards so every
    -- unread weight survives. Round zero needs no matrices.
    let width := ((1 <<< n) * (1-wiszero r)) &&& 31
    for i in [0:width] do
      let k := width-1-i
      let (a,b,c,d) := matrix s[Query.matrix k]
      let pos := Query.matrix (4*k)
      s[pos] := a
      s[pos+1] := b
      s[pos+2] := c
      s[pos+3] := d
    let mut digest := h
    let mut valid := 1
    let mut left := 7
    for j in [0:q] do
      let refill := wiszero left
      digest := choose refill (Adder.keccak cd [digest]) digest
      left := choose refill 8 left
      let idx := reverseField ((digest <<< (32*(8-left))) >>> 128) &&& ((1 <<< depth)-1)
      left := left-1
      let x := power idx (24-depth)
      let (pos,ok) ← paths r j idx depth
      valid := valid &&& ok
      let value ← queryRow s r pos lam width
      -- Keep the terminal point and value together in slots 442..455.
      -- Earlier rounds use the future coefficient slots until combination.
      let terminal := weq r 4
      s[dst+j] := x + ((terminal*value) <<< 32)
      s[choose terminal Query.result (dst+q+2+j)] := value
    s[QueryResult.digest] := digest
    s[QueryResult.left] := left
    s[QueryResult.valid] := valid
    return s

-- Independent arithmetic entry points keep this array pass self-contained.
@[plain_fn] def monoMul (x y : Nat) := E4.product x y
@[plain_fn] def monoPlus (x y : Nat) := E4.add x y
@[plain_fn] def monoMinus (x y : Nat) := E4.sub x y

-- Pair consecutive factors (1-a+a*x)(1-b+b*x²). Each coefficient
-- is canonical. Four products of base-field elements fit a 64-bit lane.
-- All rounds use suffixes of the same seven pairs, starting at slot 2.
def pairWeights (input : Array Nat) : View (Array Nat) := adder_do
  unchecked do
    let mut s := Array.replicate 28 (0 : Nat)
    for i in [0:7] do
      let a := input[Query.fold 2+2*i]
      let b := input[Query.fold 3+2*i]
      let ab := monoMul a b
      let u := monoMinus a ab
      let v := monoMinus b ab
      let pos := 4*i
      s[pos] := Lanes.spread (monoMinus (monoMinus 1 a) v)
      s[pos+1] := Lanes.spread u
      s[pos+2] := Lanes.spread v
      s[pos+3] := Lanes.spread ab
    return s

def mono (s weights : Array Nat) (dst q k : Nat) : View Nat := adder_do
  unchecked do
    let mut total := 0
    for j in [0:q] do
      let mut x := s[dst+j]
      let mut factor := s[dst+q+2+j]
      -- Share the pair loop and Horner continuation across both parities.
      for _ in [0:(k &&& 1)] do
        let shifted := Lanes.spread s[Query.fold 1] * (x + (prime-1))
        factor := monoMul factor (Lanes.pack (shifted + 1))
        x := mulmod x x prime
      for i in [0:(k >>> 1)] do
        let pos := 28-4*(k >>> 1)+4*i
        let x2 := mulmod x x prime
        let x3 := mulmod x2 x prime
        let weight := weights[pos] + x*weights[pos+1] + x2*weights[pos+2] + x3*weights[pos+3]
        factor := monoMul factor (Lanes.pack weight)
        x := mulmod x2 x2 prime
      let value ← horner s x
      total := E4.add total (monoMul factor value)
    return total

def affine (s coeffs : Array Nat) (pos scale k : Nat) : View Nat := adder_do
  unchecked do
    let mut factor := scale
    for i in [0:k] do
      let x := s[pos+i]
      let y := s[Query.initial 0-k+i]
      factor := monoMul factor (E4.add (E4.sub 1 y) (monoMul x (E4.sub (E4.add y y) 1)))
    let mut v := Array.replicate 16 (0 : Nat)
    let first := s[pos+k]
    for j in [0:16] do
      let a := coeffs[2*j]
      v[j] := E4.add a (monoMul first (E4.sub coeffs[1+2*j] a))
    for i in [0:4] do
      let t := s[pos+k+1+i]
      for j in [0:(8 >>> i)] do
        let a := v[2*j]
        v[j] := E4.add a (monoMul t (E4.sub v[2*j+1] a))
    return monoMul factor v[0]

def aggregate (s : Array Nat) : View Nat := adder_do
  unchecked do
    -- All nine affine folds use the same compact coefficients.
    let mut coeffs := Array.replicate 32 (0 : Nat)
    for i in [0:32] do
      coeffs[i] := Lanes.pack s[Query.coeff i]
    let initial ← affine s coeffs (Query.initial 0) 1 16
    let mut total := initial
    let queries : Array Nat := #[45,29,21,17]
    let ks : Array Nat := #[15,12,8,4]
    let mut dst := Query.round0 0
    for r in [0:4] do
      let q := queries[r]
      let k := ks[r]
      let a ← affine s coeffs (Query.ood (42*r)) s[dst+q] k
      let b ← affine s coeffs (Query.ood 21+42*r) s[dst+q+1] k
      let c := s[QueryResult.sums r]
      total := monoPlus total (monoPlus (monoPlus a b) c)
      dst := dst+2*q+2
    return weq total s[Query.claim]

-- All 126 Horner evaluations use just the query state. Check the last
-- 14 folds and reuse the expired matrices for the four monomial sums.
def finishQueries (input : Array Nat) : View (Array Nat) := adder_do
  unchecked do
    let mut s := input
    let mut valid := 1
    for j in [0:14] do
      let pair := s[Query.terminal j]
      let expected ← horner s (pair &&& 0xffffffff)
      valid := valid &&& weq (pair >>> 32) expected
    let weights ← pairWeights s
    let c0 ← mono s weights (Query.round0 0) 45 15
    let c1 ← mono s weights (Query.round1 0) 29 12
    let c2 ← mono s weights (Query.round2 0) 21 8
    let c3 ← mono s weights (Query.round3 0) 17 4
    s[QueryResult.sums 0] := c0
    s[QueryResult.sums 1] := c1
    s[QueryResult.sums 2] := c2
    s[QueryResult.sums 3] := c3
    let ok ← aggregate s
    s[Query.result] := valid &&& ok
    return s

-- Absorb the two out-of-domain evaluations for a nonterminal round.
def observeOod (input : Array Nat) (seed folded r ood : Nat) : View (Array Nat) := adder_do
  unchecked do
    let cd ← context
    let mut digest := seed
    let mut valid := 1
    let mut s := input
    for j in [0:2] do
      let mut left := 8
      for i in [0:(21-folded)] do
        let (d,l,x,ok) ← squeeze digest left
        digest := d
        left := l
        valid := valid &&& ok
        s[Query.ood (42*r)+21*j+i] := x
      digest := choose (wiszero j) (keccakOf cd [(digest,0,32),((← View.loadWord ood),0,16)])
        (keccakOf cd [(digest,0,32),((← View.loadWord (ood+16)),0,16),((← View.loadWord (81490+4*(r+folded))),0,4)])
    s[QueryResult.digest] := digest
    s[QueryResult.valid] := valid
    return s

-- Read the opening before reusing its slot for the next coefficient.
@[plain_fn] def accumulate (claim value coeff x : Nat) :=
  let weight := mul coeff x
  (E4.add claim (mul value weight), weight)

-- Each round consumes its part of the folding randomness in order.
def rounds (input : Array Nat) (h initial lam : Nat) : View (Array Nat) := adder_do
  unchecked do
    let cd ← context
    let mut s := input
    let folds : Array Nat := #[1,3,4,4,4]
    let queries : Array Nat := #[45,29,21,17,14]
    let mut digest := h
    let mut claim := initial
    let mut valid := 1
    let mut folded := 0
    let mut dst := Query.round0 0
    for r in [0:5] do
      let start := folded
      let n := folds[r]
      let q := queries[r]
      for _ in [0:n] do
        let (d,v,x,ok) ← step digest claim folded r
        digest := d
        claim := v
        valid := valid &&& ok
        s[Query.fold folded] := x
        folded := folded+1
      let ood := 61114+32*r
      if r == 4 then
        let d ← finalDigest digest
        digest := d
      else
        digest := Adder.keccak cd [digest,(← View.loadWord (84106+32*r))]
        s ← observeOod s digest folded r ood
        digest := s[QueryResult.digest]
        valid := valid &&& s[QueryResult.valid]
      valid := valid &&& ground digest
      s ← basis s (Query.matrix 0) start n
      s ← query s r digest n dst lam
      digest := s[QueryResult.digest]
      valid := valid &&& s[QueryResult.valid]
      -- Keep the conditional loop so the query header is read before the in-place updates.
      for _ in [0:(wlt r 4)] do
        let (next,_l,x,ok) ← squeeze digest s[QueryResult.left]
        digest := next
        valid := valid &&& ok
        let mut coeff := 1
        s[dst+q] := E4.read cd ood
        s[dst+q+1] := E4.read cd (ood+16)
        for k in [0:((q+2) &&& 63)] do
          let (sum,weight) := accumulate claim s[dst+q+k] coeff x
          claim := sum
          coeff := weight
          s[dst+q+k] := weight
        dst := dst+2*q+2
    s[Query.claim] := claim
    s ← finishQueries s
    s[Query.result] := valid &&& s[Query.result]
    return s

end Whir
