import Circuit
set_option adder.coreOnly true
open Adder.Surface Adder.Surface.View
open scoped Adder.Surface.WordOps
open Adder (choose weq wlt wiszero)
set_option maxRecDepth 32000

namespace Airbender
open State (point mem valid seed cursor claim mixing)

def decode (input : Array Nat)
    (n : Nat) : View (Array Nat) := adder_do
  unchecked do
    let cd ← context
    let run : Run := ⟨input[cursor], n⟩
    let mut s := input
    let mut ok := s[valid] &&& padded cd run
    for i in [0:(n >>> 1)] do
      let (a, b, v) ← decodePair s[cursor] i
      ok := ok &&& v
      s[2*i] := a
      s[2*i+1] := b
    s[valid] := ok
    s[cursor] := (Run.mk s[cursor] n).stop
    return s

-- ROM permutations for the two circuit layers with extra cache entries.
@[adder_pure] def column (n i : Nat) :=
  let last : Array Nat := #[
    38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53,
    54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69,
    70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85,
    86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 2, 3, 5, 6, 7, 8,
    9, 10, 11, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26,
    27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 128, 129, 130, 131, 112,
    113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 0,
    1, 4, 12, 13, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105]
  choose (weq n 106) last[i]! i

def oddTranscript (s : Array Nat) : View Nat := adder_do
  unchecked do
    let order : Array Nat := #[
      0, 1, 2, 3, 4, 5, 6, 7, 48, 49, 50, 51, 52, 53, 54, 55,
      56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71,
      72, 73, 112, 113, 114, 115, 116, 8, 9, 10, 11, 12, 13, 14, 15, 16,
      17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32,
      33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47]
    let mut image := Array.replicate 40 (0 : Nat)
    image[0] := pack s[seed] s[0]
    for i in [0:39] do
      image[1+i] := pack s[order[1+2*i]] s[order[2+2*i]]
    let h ← View.keccakPrefixRange (header := [(s[seed], 0, 16)]) (xs := image)
      (start := 0) (count := 40) (off := 0) (width := 32)
    return h

def evenTranscript (input : Array Nat)
    (n : Nat) : View Nat := adder_do
  unchecked do
    let cd ← context
    let len := ((n >>> 1) + 10*weq n 106) &&& 63
    let mut image := Array.replicate 64 (0 : Nat)
    image[0] := input[seed]
    for i in [0:len] do
      image[i+1] := pack input[column n (2*i)] input[column n (2*i+1)]
    return Adder.keccakBytes cd (Adder.arrBytes (a := image) (start := 0) (count := len+1) (width := 32))

def transcript (input : Array Nat) (n : Nat) : View Nat := adder_do
  let mut d := 0
  if n == 74 then
    d ← oddTranscript input
  else
    d ← evenTranscript input n
  return d

def absorb (input : Array Nat)
    (n : Nat) : View (Array Nat) := adder_do
  unchecked do
    let cd ← context
    let d ← transcript input n
    let mut output := input
    output[seed] := Adder.keccak cd [d]
    return output

def startGkr (input : Array Nat) : View (Array Nat) := adder_do
  unchecked do
    let cd ← context
    let (start, ok) ← work (← initialSeed) 685 20
    let mut s := input
    let mut h := start
    for i in [0:9] do
      h := Adder.keccak cd [h]
      s[mem i] := challenge h
    s[seed] := h
    s[valid] := ok
    s[cursor] := 693
    s ← decode s 40
    let matchesBoundary ← boundaries s
    s[valid] := s[valid] &&& matchesBoundary
    s ← absorb s 40
    let x := challenge s[seed]
    let hy := Adder.keccak cd [s[seed]]
    let y := challenge hy
    s[point 0] := x
    s[point 1] := y
    s[seed] := Adder.keccak cd [hy]
    for i in [0:10] do
      let x := s[point 0]
      let y := s[point 1]
      let lo := interpolate x s[4*i] s[4*i+1]
      let hi := interpolate x s[4*i+2] s[4*i+3]
      s[i] := interpolate y lo hi
    return s

-- Reconstruct the factored polynomial from the running claim, absorb
-- the expanded cubic, then replace the old point by its new challenge.
def sumcheck (input : Array Nat)
    (rounds arity : Nat) : View (Array Nat) := adder_do
  unchecked do
    let cd ← context
    let mut s := input
    let mut h := s[seed]
    let alpha := challenge h
    let mut v := 0
    for i in [0:arity] do
      v := horner alpha v s[arity - 1 - i]
    let run : Run := ⟨s[cursor], 2*rounds⟩
    let mut ok := s[valid] &&& padded cd run
    for i in [0:rounds] do
      let (b, c, canonical) ← decodePair s[cursor] i
      ok := ok &&& canonical
      let z := s[point i]
      let a := p + v - mul z (b+c)
      let t := p+1-z
      let u := p+2*z-1
      let low := pack (mul t a) (reduce (mul t b + mul u a))
      let high := pack (reduce (mul t c + mul u b)) (mul u c)
      h := Adder.keccak cd [Adder.keccakOf cd [(h, 0, 32), (low, 0, 32), (high, 0, 32)]]
      let r := challenge h
      v := reduce (a + mul r (b + mul r c))
      s[point i] := r
    s[mixing] := challenge s[seed]
    s[claim] := v
    s[valid] := ok
    s[cursor] := (Run.mk s[cursor] (2*rounds)).stop
    s[seed] := h
    return s

def linesCheck (s : Array Nat)
    (k a : Nat) : View Nat := adder_do
  unchecked do
    let mut v := 0
    for i in [0:10] do
      let j := 9-i
      -- Only the final reduction exchanges the two leading pairs.
      let col := j ^^^ (2*weq k 21*wlt j 4)
      let x := s[2*col]
      let y := s[2*col+1]
      let num := wlt 1 j &&& wlt j 8 &&& wiszero (j &&& 1)
      let cross := reduce (x*s[2*col+3] + y*s[2*col+2])
      v := horner a v (choose num cross (mul x y))
    return weq (reduce v) s[claim]

def compress (input : Array Nat) : View (Array Nat) := adder_do
  unchecked do
    let cd ← context
    let mut s := input
    for i in [0:20] do
      let k := i+2
      s ← sumcheck s k 10
      s ← decode s 20
      let ok ← linesCheck s k s[mixing]
      s[valid] := s[valid] &&& ok
      s ← absorb s 20

      for j in [0:k] do
        s[point k-j] := s[point k-j-1]
      s ← store s (point 0) (challenge s[seed])
      s[seed] := Adder.keccak cd [s[seed]]
      for j in [0:10] do
        s[j] := interpolate s[point 0] s[2*j] s[2*j+1]
    return s

-- The last layer needs only the columns, derived values and challenges. Keep the
-- gate workspace private and transfer just the validity bit.
def checkBase (input : Array Nat) : View (Array Nat) := adder_do
  unchecked do
    let mut t := State.zeros
    for i in [0:132] do
      t[i] := input[i]
    -- Copy the contiguous point and memory challenges.
    for i in [0:34] do
      t[point 0+i] := input[point 0+i]
    t ← relations t
    let rhs ← baseGates t input[mixing]
    let mut output := input
    output[valid] := input[valid] &&& weq rhs input[claim]
    return output

def circuit (input : Array Nat) : View (Array Nat) := adder_do
  unchecked do
    let mut s := input
    let arities : Array Nat := #[10, 12, 18, 26, 74, 106]
    for i in [0:4] do
      s ← sumcheck s 22 arities[i]
      let n := arities[i+1]
      s ← decode s n
      if i == 3 then
        s ← vectors s
      let rhs ← upper s (4-i) s[mixing]
      s[valid] := s[valid] &&& weq rhs s[claim]
      s ← absorb s n
    s ← sumcheck s 22 74
    s ← decode s 106
    s ← baseCache s
    s ← virtuals s
    s ← checkBase s
    s ← absorb s 106
    return s

end Airbender
