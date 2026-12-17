import Gkr
set_option adder.coreOnly true
open Adder.Surface Adder.Surface.View
open scoped Adder.Surface.WordOps
open Adder (choose weq wlt wiszero)
set_option maxRecDepth 32000

namespace Airbender
open State (point valid seed cursor claim weight active coord delin)
open Oracle (coeff powers basis gamma folds cap nextCap)

@[adder_pure] abbrev rootInv : Nat := 0x0521CD7F2760EB0D44309DC8A890B5C2

def handoff (input : Array Nat) : View (Array Nat) := adder_do
  unchecked do
    let cd ← context
    let mut s := input
    let mut h := s[seed]
    for i in [0:3] do
      h := Adder.keccak cd [h]
      s[point 22+i] := challenge h
    let (d, ok) ← work h (whirStart-8) 32
    s[valid] := s[valid] &&& ok
    h := Adder.keccak cd [d]
    let mut acc := 0
    let mut coeff := 1
    -- Columns 106..111 are zero padding of the last setup pack.
    for i in [0:14] do
      s[gamma i] := coeff
      let j := 8*i
      let x := s[point 22]
      let y := s[point 23]
      let u := interpolate y (interpolate x s[j] s[j+1]) (interpolate x s[j+2] s[j+3])
      let v := interpolate y (interpolate x s[j+4] s[j+5]) (interpolate x s[j+6] s[j+7])
      acc := acc + mul coeff (interpolate s[point 24] u v)
      coeff := mul coeff (challenge h)
    for i in [0:16] do
      s[cap i] := cd (285+25*i) &&& digestMask
    s[seed] := h
    s[cursor] := whirStart
    s[weight] := 1
    s[claim] := reduce acc
    return s

@[adder_pure] def eqFactor (a z : Nat) := reduce (p+1-a + mul (p+2*a-1) z)

-- Multiply each coefficient into the corresponding prefix weight on
-- insertion. No separate coefficient vector is needed at the end.
def foldRound (input : Array Nat)
    (n difficulty : Nat) : View (Array Nat) := adder_do
  unchecked do
    let cd ← context
    let mut s := input
    let run : Run := ⟨s[cursor], 2*n⟩
    let mut ok := s[valid] &&& padded cd run
    let mut h := s[seed]
    let mut v := s[claim]
    let mut pref := s[weight]
    for j in [0:n] do
      let (c0, c2, canonical) ← decodePair s[cursor] j
      let c1 := reduce (3*p+v-2*c0-c2)
      let t := Adder.keccakOf cd [(h, 0, 32), (pack c0 c1, 0, 32), (c2, 16, 16)]
      let (d, pass) ← work t ((Run.mk s[cursor] (2*n)).stop+8*j) difficulty
      ok := ok &&& canonical &&& pass
      h := Adder.keccak cd [d]
      let a := challenge h
      v := reduce (c0 + mul a (c1 + mul a c2))
      s ← store s (folds j) a
      for i in [0:(s[active] &&& 127)] do
        let k := powers (2*i)
        let x := s[k]
        s[k+1] := mul s[k+1] (eqFactor s[folds j] x)
        s[k] := mul s[k] s[k]
      pref := mul pref (eqFactor s[folds j] s[point s[coord]+j])
    -- Products of challenges give the linear weights of all leaf lanes.
    s[basis 0] := 1
    for j in [0:n] do
      let len := 1 <<< j
      for i in [0:(len &&& 31)] do
        s[basis len+i] := mul s[basis i] s[folds j]
    s[valid] := ok
    s[seed] := h
    s[claim] := v
    s[weight] := pref
    s[coord] := s[coord]+n
    s[cursor] := (Run.mk s[cursor] (2*n)).stop+8*n
    return s

def observe (input : Array Nat)
    (bits : Nat) : View (Array Nat) := adder_do
  unchecked do
    let cd ← context
    let mut s := input
    let mut image := Array.replicate 17 (0 : Nat)
    image[0] := s[seed]
    for i in [0:16] do
      let d := cd (s[cursor]+25*i) &&& digestMask
      s[nextCap i] := d
      image[1+i] := swapLanes d
    let h := Adder.keccakBytes cd (Adder.arrBytes (a := image) (start := 0) (count := 17) (width := 32))
    let pos := s[cursor]
    let (d, ok) ← work h (pos+400) bits
    let x := Adder.keccak cd [d]
    let y := cd (pos+408) >>> 128
    s[powers (2*s[active])] := challenge x
    s[delin] := y
    s[valid] := s[valid] &&& ok &&& wlt y p
    s[seed] := Adder.keccakOf cd [(x, 0, 32), (y, 16, 16)]
    s[cursor] := s[cursor]+424
    return s

def coefficients (input : Array Nat) : View (Array Nat) := adder_do
  unchecked do
    let cd ← context
    let mut s := input
    let mut image := Array.replicate 33 (0 : Nat)
    image[0] := s[seed]
    let mut ok := s[valid]
    for i in [0:32] do
      let (x, y, v) ← decodePair s[cursor] i
      ok := ok &&& v
      image[1+i] := pack x y
      s[coeff (2*i)] := x
      s[coeff (2*i+1)] := y
    let h := Adder.keccakBytes cd (Adder.arrBytes (a := image) (start := 0) (count := 33) (width := 32))
    s[seed] := h
    s[cursor] := s[cursor]+984
    s[valid] := ok
    return s

def monomial (s : Array Nat)
    (x : Nat) : View Nat := adder_do
  unchecked do
    let mut v := 0
    for i in [0:8] do
      let k := coeff 63-8*i
      v := horner x v s[k]
      v := horner x v s[k-1]
      v := horner x v s[k-2]
      v := horner x v s[k-3]
      v := horner x v s[k-4]
      v := horner x v s[k-5]
      v := horner x v s[k-6]
      v := horner x v s[k-7]
    return reduce v

-- Evaluate the final polynomial at the accumulated powers. Fold its
-- coefficients in place at the six remaining GKR coordinates.
def terminal (input : Array Nat) : View Nat := adder_do
  unchecked do
    let mut s := input
    let mut total := 0
    for i in [0:71] do
      let j := powers (2*i)
      let v ← monomial s s[j]
      total := total + mul v s[j+1]
    for i in [0:6] do
      for j in [0:(32 >>> i)] do
        let x := s[point 19+i]
        s[j] := reduce (s[2*j] + mul x s[2*j+1])
    return weq (reduce (total + mul s[weight] s[coeff 0])) s[claim]

end Airbender
