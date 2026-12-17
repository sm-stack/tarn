import Fold
set_option adder.coreOnly true
open Adder.Surface Adder.Surface.View
open scoped Adder.Surface.WordOps
open Adder (choose weq wlt wiszero)
set_option maxRecDepth 32000

namespace Airbender
open State (valid seed cursor claim active delin lowLane highLane)
open Oracle (powers basis gamma folds cap nextCap draws leaf leafX)

def power (root exponent : Nat) : View Nat := adder_do
  let mut x := root
  let mut v := 1
  for i in [0:8] do
    let nibble := exponent >>> (4*i)
    let y := mul x x
    let z := mul y y
    let w := mul z z
    let a := choose (nibble &&& 1) x 1
    let b := choose (nibble &&& 2) y 1
    let c := choose (nibble &&& 4) z 1
    let d := choose (nibble &&& 8) w 1
    v := mul v (mul (mul a b) (mul c d))
    x := mul w w
  return v

@[adder_pure] def reverseStep (x : Nat)
    (m k : Nat) := ((x >>> k) &&& m) ||| ((x &&& m) <<< k)

-- Low coset bits become the most significant path bits in reverse order.
@[plain_fn] def physical (idx : Nat)
    (bits coset : Nat) :=
  let a := reverseStep idx 0x5555 1
  let b := reverseStep a 0x3333 2
  let c := reverseStep b 0x0f0f 4
  let d := reverseStep c 0xff 8
  (idx >>> coset) ||| ((d >>> (16-coset)) <<< (bits-coset))

@[adder_pure] def parent (cd : Call)
    (h sibling : Nat) (bit : Nat) :=
  let flip := (h ^^^ sibling)*bit
  Adder.keccak cd [h ^^^ flip, sibling ^^^ flip] &&& digestMask

def climb (pos depth : Nat)
    (index node : Nat) : View Nat := adder_do
  let cd ← context
  let mut h := node &&& digestMask
  for i in [0:(depth >>> 2)] do
    let start := pos+100*i
    let b := index >>> (4*i)
    h := parent (cd := cd) (h := h) (sibling := cd start &&& digestMask) (bit := b &&& 1)
    h := parent (cd := cd) (h := h) (sibling := cd (start+25) &&& digestMask) (bit := (b >>> 1) &&& 1)
    h := parent (cd := cd) (h := h) (sibling := cd (start+50) &&& digestMask) (bit := (b >>> 2) &&& 1)
    h := parent (cd := cd) (h := h) (sibling := cd (start+75) &&& digestMask) (bit := (b >>> 3) &&& 1)
  for j in [0:(depth &&& 3)] do
    let i := (depth &&& 28)+j
    h := parent (cd := cd) (h := h) (sibling := cd (pos+25*i) &&& digestMask) (bit := (index >>> i) &&& 1)
  return h

-- The first round opens both the witness and the level-9 setup frontier.
-- Its one coset fold has half-power table [1].
def initialPath (input : Array Nat)
    (path j : Nat) : View (Array Nat) := adder_do
  unchecked do
    let cd ← context
    let mut s := input
    let mut ok := s[valid]
    let mut lo := s[lowLane]
    let mut hi := s[highLane]
    let mut image := Array.replicate 12 (0 : Nat)
    let n := 12-10*j
    for i in [0:n] do
      let (a, b, v) ← decodePair s[cursor] i
      image[i] := pack a b
      let c := s[gamma (12*j)+i]
      ok := ok &&& v
      lo := lo + mul c a
      hi := hi + mul c b
    let run : Run := ⟨s[cursor], 2*n⟩
    let h := Adder.keccakBytes cd (Adder.arrBytes (a := image) (start := 0) (count := n) (width := 32))
    let depth := 27-5*j
    let top ← climb (pos := run.stop) (depth := depth) (index := path) (node := h)
    let root := s[cap (path >>> 27)]
    let expected := root + j*(frontierNode (path >>> 22)-root)
    s[valid] := ok &&& padded cd run &&& weq top expected
    s[cursor] := (Run.mk s[cursor] (2*n)).stop+25*depth
    s[lowLane] := lo
    s[highLane] := hi
    return s

def firstQuery (input : Array Nat)
    (idx path : Nat) : View (Array Nat) := adder_do
  unchecked do
    let mut s := input
    s[lowLane] := 0
    s[highLane] := 0
    s ← initialPath s path 0
    s ← initialPath s path 1
    let lo := s[lowLane]
    let hi := s[highLane]
    let inv ← power rootInv idx
    let t := mul (mul inv s[folds 0]) (14*p+lo-hi)
    s[leaf] := mul (lo+hi+t) 0x3800000000000000000000000000001
    return s

def readLeaf (input : Array Nat)
    (path depth : Nat) (n : Nat) : View (Array Nat) := adder_do
  unchecked do
    let cd ← context
    let mut s := input
    let mut ok := s[valid]
    let mut v := 0
    let mut image := Array.replicate 16 (0 : Nat)
    for i in [0:(n >>> 1)] do
      let (a, b, canonical) ← decodePair s[cursor] i
      ok := ok &&& canonical
      image[i] := pack a b
      v := v + mul a s[basis (2*i)] + mul b s[basis (2*i)+1]
    let h := Adder.keccakBytes cd (Adder.arrBytes (a := image) (start := 0) (count := n >>> 1) (width := 32))
    let run : Run := ⟨s[cursor], n⟩
    let top ← climb (pos := run.stop) (depth := depth) (index := path) (node := h)
    s[valid] := ok &&& weq top s[cap (path >>> depth)]
    s[leaf] := reduce v
    s[cursor] := (Run.mk s[cursor] n).stop+25*depth
    return s

-- Keep the sampled index live independently of the mutable leaf workspace.
def openQuery (input : Array Nat)
    (idx : Nat) (round n : Nat) : View (Array Nat) := adder_do
  unchecked do
    let mut s := input
    let widths : Array Nat := #[31, 28, 25, 22, 19]
    let cosets : Array Nat := #[7, 8, 10, 12, 13]
    -- Oracle roots raised to 2^fold before exponentiation by the query.
    let roots : Array Nat := #[0x293b319b108c8a856bf8b8ab7799ecd,
      0x5fd71148d95a18efc56d58616c042d7, 0xdec53d5a27f17177c34ccf370f10ba,
      0x1aa24a40bae9eb877446f9001b0e53a, 0x2d19d885c39792500b0e1f3b13c6f70]
    let bits := widths[round]
    let path := physical idx bits cosets[round]
    if round == 0 then
      s ← firstQuery s idx path
    else
      s ← readLeaf (input := s) (path := path) (depth := bits-4) (n := 1 <<< n)
    let x ← power roots[round] idx
    s[leafX] := x
    if round == 4 then
      let y ← monomial s s[leafX]
      s[valid] := s[valid] &&& weq y s[leaf]
    return s

def drawBlock (input : Array Nat)
    (i h : Nat) : View (Array Nat) := adder_do
  unchecked do
    let mut s := input
    let w := swapLanes h
    for j in [0:8] do
      s[draws (8*i)+j] := (w >>> (224-32*j)) &&& 0xffffffff
    return s

def stageQuery (s : Array Nat)
    (append alpha : Nat) : View (Array Nat) := adder_do
  unchecked do
    let mut output := s
    output[choose append (powers (2*s[active])+1) highLane] := alpha
    return output

def queries (input : Array Nat)
    (round n : Nat) : View (Array Nat) := adder_do
  unchecked do
    let cd ← context
    let mut s := input
    let counts : Array Nat := #[21, 19, 15, 12, 11]
    let widths : Array Nat := #[31, 28, 25, 22, 19]
    let difficulties : Array Nat := #[32, 29, 29, 31, 31]
    let q := counts[round]
    let bits := widths[round]
    let (d, pass) ← work s[seed] s[cursor] difficulties[round]
    s ← store s cursor (s[cursor]+8)
    s[valid] := s[valid] &&& pass
    let mut h := d
    -- Skip the first 32 bits and read crossing windows in little-endian order.
    for i in [0:(((q*bits+287) >>> 8) &&& 3)] do
      h := Adder.keccak cd [h]
      s ← drawBlock s i h
    h := Adder.keccak cd [h]
    let alpha := challenge h
    let mut coeff := alpha
    let append := wlt round 4
    -- On the last round there are no more weights. Redirect the two
    -- scratch writes past the live state so the basis remains intact.
    s ← stageQuery s append alpha
    let mut size := s[active]+append
    let mut v := s[claim] + append*mul alpha s[delin]
    for j in [0:(q &&& 31)] do
      let offset := j*bits
      let k := draws 1+(offset >>> 5)
      let w := s[k] ||| (s[k+1] <<< 32)
      let idx := (w >>> (offset &&& 31)) &&& ((1 <<< bits)-1)
      s ← openQuery (input := s) (idx := idx) (round := round) (n := n)
      coeff := mul coeff alpha
      let dst := choose append (powers (2*size)) lowLane
      s[dst] := s[leafX]
      s[dst+1] := coeff
      v := v + append*mul coeff s[leaf]
      size := size+append
    for j in [0:16] do
      s[cap j] := s[nextCap j]
    s[seed] := h
    s[claim] := reduce v
    s[active] := size
    return s

-- Each internal round commits to a new cap and one out-of-domain value.
def internalRound (input : Array Nat)
    (round folds : Nat)
    (foldBits oodBits : Nat)
    (endByte : Nat) : View (Array Nat) := adder_do
  unchecked do
    let folded ← foldRound input folds foldBits
    let observed ← observe folded oodBits
    let result ← queries observed round folds
    let mut output := result
    output[valid] := result[valid] &&& weq result[cursor] endByte
    return output

-- Keep the profile schedule explicit. The last round absorbs coefficients
-- in place of a new cap, then checks its leaves against that polynomial.
def whir (input : Array Nat) : View (Array Nat) := adder_do
  unchecked do
    let mut s := input
    s ← internalRound (input := s) (round := 0) (folds := 1) (foldBits := 28)
      (oodBits := 12) (endByte := 56818)
    s ← internalRound (input := s) (round := 1) (folds := 4) (foldBits := 29)
      (oodBits := 10) (endByte := 73479)
    s ← internalRound (input := s) (round := 2) (folds := 5) (foldBits := 30)
      (oodBits := 7) (endByte := 89360)
    s ← internalRound (input := s) (round := 3) (folds := 5) (foldBits := 30)
      (oodBits := 3) (endByte := 101290)
    s ← foldRound s 4 28
    s ← coefficients s
    s ← queries s 4 4
    s[valid] := s[valid] &&& weq s[active] 71
    return s

end Airbender
