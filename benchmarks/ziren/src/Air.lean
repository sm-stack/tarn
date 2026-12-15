import Constants
import Lanes
import Poseidon
open Adder.Surface Adder.Surface.View Ziren
open Adder (choose weq wlt wiszero)
open Fold Lanes
open E4 (prime)
namespace AIR
-- An aligned window of LE128 openings and a small argument header.
def read (p : Array Nat) (offset : Nat) := p[(offset-openingBase) >>> 4]!
def packed (x : Nat) := Lanes.pack x

set_option maxHeartbeats 900000
set_option maxRecDepth 32000

-- Each base ALU row contributes five constraints to the Horner chain.
def baseRow (p : Array Nat) (x acc i : Nat) :=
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
def project (p : Array Nat) (x pos : Nat) :=
  let a := plus (mul x (read p pos)) (read p (pos+16))
  plus (mul x (plus (mul x a) (read p (pos+32)))) (read p (pos+48))

-- Starting at T^4 u = 3u, descend to T^3 u, T^2 u and T u.
-- Each step multiplies the projection by x and corrects the
-- coefficient crossing the boundary by (1 - 3*x^4).
def convolution (p : Array Nat) (x vOff pos base correction : Nat) :=
  let r := plus (mul x (plus base (plus base base))) (mul correction (read p pos))
  let q := plus (mul x r) (mul correction (read p (pos+16)))
  let prod := plus (mul x q) (mul correction (read p (pos+32)))
  plus (plus (mul base (read p (vOff+0))) (mul prod (read p (vOff+16))))
    (plus (mul q (read p (vOff+32))) (mul r (read p (vOff+48))))

def extRow (p : Array Nat) (x acc i : Nat) :=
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
def permutation (p : Array Nat) (x : Nat) : View Nat := do
  let mut t := Array.replicate 32 (0 : Nat)
  for i in [0:(localCount 4 x)] do
    let pos := 51482+64*i
    let a := spread (read p pos)
    let b := spread (read p (pos+16))
    let c := spread (read p (pos+32))
    let d := spread (read p (pos+48))
    let total := a+b+c+d
    t := t.set! (16+4*i) (total+a+2*b)
    t := t.set! (17+4*i) (total+b+2*c)
    t := t.set! (18+4*i) (total+c+2*d)
    t := t.set! (19+4*i) (total+d+2*a)
  for i in [0:(localCount 16 x)] do
    let j := 16+(i &&& 3)
    t := t.set! i (packed (t[16+i]! + t[j]! + t[j+4]! + t[j+8]! + t[j+12]!))
  let initial := t
  let ends : Array Nat := #[12900,12964,13028,13348,13156,13220,13284,13488]
  let mut acc := 0
  for i in [0:(localCount 8 x)] do
    let target := 54346+256*i
    for j in [0:(localCount 16 x)] do
      let k := (KB.outer[4*i+(j >>> 2)]! >>> (64*(j &&& 3))) &&& 0xffffffff
      let input := choose (wiszero i) initial[j]! (read p (51482+256*i+16*j))
      let r := minus (read p (target+16*j)) (cube input k)
      acc := plus (mul x acc) r
    let mut mixed := Array.replicate 32 (0 : Nat)
    for i in [0:(localCount 4 x)] do
      let pos := target+64*i
      let a := spread (read p pos)
      let b := spread (read p (pos+16))
      let c := spread (read p (pos+32))
      let d := spread (read p (pos+48))
      let total := a+b+c+d
      mixed := mixed.set! (16+4*i) (total+a+2*b)
      mixed := mixed.set! (17+4*i) (total+b+2*c)
      mixed := mixed.set! (18+4*i) (total+c+2*d)
      mixed := mixed.set! (19+4*i) (total+d+2*a)
    for i in [0:(localCount 16 x)] do
      let j := 16+(i &&& 3)
      mixed := mixed.set! i (packed (mixed[16+i]! + mixed[j]! + mixed[j+4]! + mixed[j+8]! + mixed[j+12]!))
    let output := mixed
    for j in [0:(localCount 16 x)] do
      let v := read p (fieldsStart+4*ends[i]!+16*j)
      acc := plus (mul x acc) (minus v output[j]!)
  let diag : Array Nat := #[1,2,1065353217,3,4,1065353216,2130706430,2130706429,
    2122383361,1864368129,2130706306,8323072,266338304,133169152,127]
  let mut firstLane := read p 53530
  let mut state := Array.replicate 15 (0 : Nat)
  for j in [0:(localCount 15 x)] do
    state := state.set! j (spread (read p (53546+16*j)))
  for i in [0:(localCount 20 x)] do
    let z := read p (56394+16*i)
    let mut total := spread z
    for j in [0:(localCount 15 x)] do
      total := total + state[j]!
    let first := packed (total + spread z * (prime-2))
    let next := read p (choose (weq i 19) 52506 (53786+16*i))
    acc := plus (mul x acc) (minus z (cube firstLane KB.inner[i]!))
    acc := plus (mul x acc) (minus next first)
    firstLane := next
    for j in [0:(localCount 15 x)] do
      state := state.set! j (normalize (total + state[j]!*diag[j]!))
  for j in [0:(localCount 15 x)] do
    acc := plus (mul x acc) (minus (read p (52522+16*j)) (packed state[j]!))
  return acc

-- The fixed polynomial has eight blocks of sixteen nonzero coefficients
-- followed by sixteen zeros each. Then come twenty single coefficients
-- alternating with zero, and a final fifteen zeros.
def constantPart (x : Nat) : View Nat := do
  let x2 := mul x x
  let x4 := mul x2 x2
  let x8 := mul x4 x4
  let x16 := mul x8 x8
  let mut b := 0
  for i in [0:(localCount 16 x)] do
    let row := constants[i]!
    for j in [0:(localCount 8 x)] do
      b := plus (mul b x) ((row >>> (32*j)) &&& 0xffffffff)
    if (i &&& 1) = 1 then
      b := mul b x16
  for i in [0:(localCount 20 x)] do
    let k := (constants[16+(i >>> 3)]! >>> (32*(i &&& 7))) &&& 0xffffffff
    b := mul (plus (mul b x) k) x
  return mul (mul (mul (mul b x8) x4) x2) x

-- Dot two contiguous stretches of LE128 openings with positive powers.
def dot (p : Array Nat) (x left len right count : Nat) : View Nat := do
  let mut acc := 0
  for j in [0:(count &&& 511)] do
    let i := count-1-j
    let pos := choose (wlt i len) (left+16*i) (right+16*(i-len))
    acc := mul x (plus acc (read p pos))
  return acc

def coord (p : Array Nat) (i : Nat) := read p (openingBase+16*i)

def gates (p : Array Nat) (a b c line : Nat) : View (Nat × Nat) := do
  let mut eq := 1
  for i in [0:(localCount 22 a)] do
    let x := coord p i
    let y := choose (weq i 21) line (p[840+i]!)
    eq := mul eq (plus (minus (minus 1 y) x) (mul y (x+x)))
  let mut base := 0
  let mut ext := 0
  for i in [0:(localCount 4 a)] do
    base := baseRow p a base i
    ext := extRow p a ext i
  let u ← dot p b 46938 12 46298 52
  let v ← dot p b 48210 48 47570 88
  let w ← dot p b 49610 1 49418 13
  let z ← dot p b 50130 8 50066 12
  let t := plus (mul c (plus base u)) (plus ext v)
  return (eq,mul eq (plus (mul c (plus (mul c t) w)) z))

def residual (p : Array Nat) (a b c eq prev : Nat) : View Nat := do
  let result ← permutation p a
  let fixed ← constantPart a
  let t := coord p 14
  let pair := mul (coord p 16) (coord p 15)
  let mut factor := mul (coord p 12) (mul (coord p 13) (plus t (mul pair (minus 1 t))))
  for j in [0:(localCount 12 a)] do
    let x := coord p (11-j)
    let y := choose (wlt j 3) x (minus 1 x)
    factor := plus (mul y factor) (x * (wlt 2 j))
  let value ← dot p b 51482 327 50698 376
  return plus (mul c prev) (mul eq (plus value (minus result (mul fixed factor))))

def select (p : Array Nat) (a b c eq prev : Nat) : View Nat := do
  let opening := read p 57314
  let mut value := 0
  for i in [0:(localCount 8 a)] do
    let x := read p (57154+16*i)
    let publicValue := p[861+i]!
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

def evaluate (p : Array Nat) : View (Array Nat) := do
  let a := p[869]!
  let b := p[870]!
  let c := p[871]!
  let (eq,alu) ← gates p a b c p[872]!
  let acc ← residual p a b c eq alu
  let target ← select p a b c eq acc
  return p.set! 0 target
end AIR
