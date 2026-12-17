import Constants
import Lanes
import Poseidon
set_option adder.coreOnly true
open Adder.Surface Adder.Surface.View Ziren
open scoped Adder.Surface.WordOps
open Adder (choose weq wlt wiszero)
open Fold Lanes
open E4 (prime)
namespace AIR
-- An aligned window of LE128 openings and a small argument header.
@[adder_pure] def read (p : Array Nat) (offset : Nat) := p[(offset-openingBase) >>> 4]!

set_option maxRecDepth 32000

-- Each base ALU row contributes five constraints to the Horner chain.
@[plain_fn] def baseRow (p : Array Nat) (x acc i : Nat) :=
  let pos := 46346+160*i
  let a := read p pos
  let b := read p (pos+16)
  let c := read p (pos+32)
  let s := plus (plus a b) (plus c (read p (pos+48)))
  let d := plus (read p (pos+64)) (read p (pos+80))
  let off := 46938+48*i
  let z := read p off
  let u := read p (off+16)
  let v := read p (off+32)
  let t := plus (mul acc x) (mul s (minus s 1))
  let t := plus (mul t x) (mul a (minus (plus u v) z))
  let t := plus (mul t x) (mul b (minus u (plus z v)))
  let t := plus (mul t x) (mul c (minus z (mul u v)))
  plus (mul t x) (mul d (minus (mul z v) u))

-- Project an extension-ALU operand onto (x^3,x^2,x,1).
@[plain_fn] def project (p : Array Nat) (x pos : Nat) :=
  let a := E4.add (mul x (read p pos)) (read p (pos+16))
  E4.add (mul x (E4.add (mul x a) (read p (pos+32)))) (read p (pos+48))

-- Starting at T^4 u = 3u, descend to T^3 u, T^2 u and T u.
-- Each step multiplies the projection by x and corrects the
-- coefficient crossing the boundary by (1 - 3*x^4).
@[plain_fn] def convolution (p : Array Nat) (x vOff pos base correction : Nat) :=
  let r := E4.add (mul x (E4.add base (E4.add base base))) (mul correction (read p pos))
  let q := E4.add (mul x r) (mul correction (read p (pos+16)))
  let prod := E4.add (mul x q) (mul correction (read p (pos+32)))
  E4.add (E4.add (mul base (read p (vOff+0))) (mul prod (read p (vOff+16))))
    (E4.add (mul q (read p (vOff+32))) (mul r (read p (vOff+48))))

@[plain_fn] def extRow (p : Array Nat) (x acc i : Nat) :=
  let pos := 47618+160*i
  let off := 48210+192*i
  let vOff := off+128
  let x2 := mul x x
  let step := mul x2 x2
  let correction := minus 1 (plus step (plus step step))
  let a := read p (pos+0)
  let b := read p (pos+16)
  let c := read p (pos+32)
  let s := plus (plus a b) (plus c (read p (pos+48)))
  let d := plus (read p (pos+64)) (read p (pos+80))
  let z := project p x off
  let u := project p x (off+64)
  let v := project p x vOff
  let t := plus (mul x acc) (mul s (minus s 1))
  let t := plus (mul t step) (mul a (minus (plus u v) z))
  let t := plus (mul t step) (mul b (minus u (plus z v)))
  let t := plus (mul t step) (mul c (minus (convolution p x vOff (off+64) u correction) z))
  plus (mul t step) (mul d (minus u (convolution p x vOff off z correction)))

-- M4 followed by column diffusion. Slots 16..31 hold the mixed rows.
-- Aggregate all external residuals before the internal rounds.
def permutation (p : Array Nat) (x : Nat) : View Nat := adder_do
  unchecked do
    let mut t := Array.replicate 32 (0 : Nat)
    for i in [0:4] do
      let pos := 51482+64*i
      let a := spread (read p pos)
      let b := spread (read p (pos+16))
      let c := spread (read p (pos+32))
      let d := spread (read p (pos+48))
      let total := a+b+c+d
      t[16+4*i] := total+a+2*b
      t[17+4*i] := total+b+2*c
      t[18+4*i] := total+c+2*d
      t[19+4*i] := total+d+2*a
    for i in [0:16] do
      let j := 16+(i &&& 3)
      t[i] := Lanes.pack (t[16+i] + t[j] + t[j+4] + t[j+8] + t[j+12])
    let ends : Array Nat := #[12900,12964,13028,13348,13156,13220,13284,13488]
    let mut acc := 0
    for i in [0:8] do
      let target := 54346+256*i
      for j in [0:16] do
        let k := (KB.outer[4*i+(j >>> 2)] >>> (64*(j &&& 3))) &&& 0xffffffff
        let input := choose (wiszero i) t[j] (read p (51482+256*i+16*j))
        let r := E4.sub (read p (target+16*j)) (cube input k)
        acc := E4.add (mul x acc) r
      let mut mixed := Array.replicate 32 (0 : Nat)
      for i in [0:4] do
        let pos := target+64*i
        let a := spread (read p pos)
        let b := spread (read p (pos+16))
        let c := spread (read p (pos+32))
        let d := spread (read p (pos+48))
        let total := a+b+c+d
        mixed[16+4*i] := total+a+2*b
        mixed[17+4*i] := total+b+2*c
        mixed[18+4*i] := total+c+2*d
        mixed[19+4*i] := total+d+2*a
      for i in [0:16] do
        let j := 16+(i &&& 3)
        mixed[i] := Lanes.pack (mixed[16+i] + mixed[j] + mixed[j+4] + mixed[j+8] + mixed[j+12])
      for j in [0:16] do
        let v := read p (fieldsStart+4*ends[i]+16*j)
        acc := E4.add (mul x acc) (E4.sub v mixed[j])
    let diag : Array Nat := #[1,2,1065353217,3,4,1065353216,2130706430,2130706429,
      2122383361,1864368129,2130706306,8323072,266338304,133169152,127]
    let mut firstLane := read p 53530
    let mut state := Array.replicate 15 (0 : Nat)
    for j in [0:15] do
      state[j] := spread (read p (53546+16*j))
    for i in [0:20] do
      let z := read p (56394+16*i)
      let mut total := spread z
      for j in [0:15] do
        total := total + state[j]
      let first := Lanes.pack (total + spread z * (prime-2))
      let next := read p (choose (weq i 19) 52506 (53786+16*i))
      acc := E4.add (mul x acc) (E4.sub z (cube firstLane KB.inner[i]))
      acc := E4.add (mul x acc) (E4.sub next first)
      firstLane := next
      for j in [0:15] do
        state[j] := normalize (total + state[j]*diag[j])
    for j in [0:15] do
      acc := E4.add (mul x acc) (E4.sub (read p (52522+16*j)) (Lanes.pack state[j]))
    return acc

-- The fixed polynomial has eight blocks of sixteen nonzero coefficients
-- followed by sixteen zeros each. Then come twenty single coefficients
-- alternating with zero, and a final fifteen zeros.
def constantPart (x : Nat) : View Nat := adder_do
  unchecked do
    let x2 := mul x x
    let x4 := mul x2 x2
    let x8 := mul x4 x4
    let x16 := mul x8 x8
    let mut b := 0
    for i in [0:16] do
      let row := constants[i]
      for j in [0:8] do
        b := E4.add (mul b x) ((row >>> (32*j)) &&& 0xffffffff)
      if (i &&& 1) == 1 then
        b := mul b x16
    for i in [0:20] do
      let k := (constants[16+(i >>> 3)] >>> (32*(i &&& 7))) &&& 0xffffffff
      b := mul (E4.add (mul b x) k) x
    return mul (mul (mul (mul b x8) x4) x2) x

-- Dot two contiguous stretches of LE128 openings with positive powers.
def dot (p : Array Nat) (x left len right count : Nat) : View Nat := adder_do
  let mut acc := 0
  -- The rewrite proof for count-1-j needs a word bound on the loop counter.
  for j in [0:(count &&& 511)] do
    let i := count-1-j
    let pos := choose (wlt i len) (left+16*i) (right+16*(i-len))
    acc := mul x (E4.add acc (read p pos))
  return acc

@[adder_pure] def coord (p : Array Nat) (i : Nat) := read p (openingBase+16*i)

def gates (p : Array Nat) (a b c line : Nat) : View (Nat × Nat) := adder_do
  unchecked do
    let mut eq := 1
    for i in [0:22] do
      let x := coord p i
      let y := choose (weq i 21) line (p[Openings.trace 0+i])
      eq := mul eq (plus (E4.sub (E4.sub 1 y) x) (mul y (x+x)))
    let mut base := 0
    let mut ext := 0
    for i in [0:4] do
      base := baseRow p a base i
      ext := extRow p a ext i
    let u ← dot p b 46938 12 46298 52
    let v ← dot p b 48210 48 47570 88
    let w ← dot p b 49610 1 49418 13
    let z ← dot p b 50130 8 50066 12
    let t := plus (mul c (plus base u)) (plus ext v)
    return (eq,mul eq (plus (mul c (plus (mul c t) w)) z))

def residual (p : Array Nat) (a b c eq prev : Nat) : View Nat := adder_do
  let result ← permutation p a
  let fixed ← constantPart a
  let t := coord p 14
  let pair := mul (coord p 16) (coord p 15)
  let mut factor := mul (coord p 12) (mul (coord p 13) (plus t (mul pair (minus 1 t))))
  for j in [0:12] do
    let x := coord p (11-j)
    let y := choose (wlt j 3) x (minus 1 x)
    factor := plus (mul y factor) (x * (wlt 2 j))
  let value ← dot p b 51482 327 50698 376
  return plus (mul c prev) (mul eq (plus value (minus result (mul fixed factor))))

def select (p : Array Nat) (a b c eq prev : Nat) : View Nat := adder_do
  unchecked do
    let opening := read p 57314
    let mut value := 0
    for i in [0:8] do
      let x := read p (57154+16*i)
      let publicValue := p[Openings.publicValues i]
      value := plus (mul x (minus publicValue opening)) (mul a value)
    let t := read p 57898
    let x := read p 57946
    let y := read p 57962
    let offset := mul t (minus y x)
    let u := minus (read p 57914) (plus x offset)
    let v := minus (read p 57930) (minus y offset)
    let first ← dot p b 57314 1 57154 11
    let second ← dot p b 57898 5 57770 13
    let acc := plus (mul c prev) (mul eq (plus value first))
    return plus (mul c acc) (mul eq (plus (plus v (mul a u)) second))

def evaluate (p : Array Nat) : View (Array Nat) := adder_do
  unchecked do
    let a := p[Openings.alpha]
    let b := p[Openings.beta]
    let c := p[Openings.gamma]
    let (eq,alu) ← gates p a b c p[Openings.line]
    let acc ← residual p a b c eq alu
    let target ← select p a b c eq acc
    let mut output := p
    output[Openings.target] := target
    return output
end AIR
