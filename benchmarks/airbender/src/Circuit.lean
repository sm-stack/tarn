import Transcript
set_option adder.coreOnly true
open Adder.Surface Adder.Surface.View
open scoped Adder.Surface.WordOps
open Adder (choose weq wlt wiszero)
set_option maxRecDepth 32000

namespace Airbender
open State (cache gates point mem)

structure Fraction where
  num : Nat
  den : Nat

@[adder_pure] def merge (a b : Fraction) : Fraction :=
  ⟨reduce (a.num*b.den + a.den*b.num), mul a.den b.den⟩

@[adder_pure] def horner (a : Nat)
    (acc x : Nat) := mul acc a + x

@[adder_pure] def rational (a acc : Nat)
    (x : Fraction) := horner a (horner a acc x.den) x.num

@[adder_pure] def aggregate (s : Array Nat)
    (i : Nat) :=
  merge ⟨s[i]!, s[i+1]!⟩ ⟨s[i+2]!, s[i+3]!⟩

@[adder_pure] def unitPair (d : Nat)
    (x y : Nat) := merge ⟨1, d+x⟩ ⟨1, d+y⟩

@[adder_pure] def extra (s : Array Nat)
    (i x : Nat) := merge ⟨s[i]!, s[i+1]!⟩ ⟨1, s[delta]!+x⟩

-- Gate order is significant. A rational gate consumes two powers of alpha.
def layer4 (s : Array Nat)
    (a : Nat) : View Nat := adder_do
  unchecked do
    let mut v := 0
    let order : Array Nat := #[11, 10, 7, 6, 5, 4, 9, 8]
    for i in [0:8] do
      v := horner a v s[order[i]]
    v := rational a v (aggregate s 0)
    return reduce v

def layer3 (s : Array Nat)
    (a : Nat) : View Nat := adder_do
  unchecked do
    let mut v := 0
    v := horner a (horner a s[17] s[16]) s[1]
    v := horner a v s[0]
    v := rational a v (aggregate s 12)
    v := rational a v (aggregate s 8)
    v := horner a (horner a v s[3]) s[2]
    v := rational a v (aggregate s 4)
    return reduce v

def layer2 (s : Array Nat)
    (a : Nat) : View Nat := adder_do
  unchecked do
    let mut v := 0
    v := horner a (horner a s[25] s[24]) s[19]
    v := rational a (horner a v s[18]) (aggregate s 20)
    v := rational a (horner a (horner a v s[13]) s[12]) (aggregate s 14)
    v := rational a (horner a (horner a v s[4]) s[3]) (aggregate s 5)
    v := rational a v (extra s 9 s[11])
    v := horner a v (interpolate s[0] 1 s[2])
    v := horner a v (interpolate s[0] 1 s[1])
    return reduce v

def layer1 (s : Array Nat)
    (a : Nat) : View Nat := adder_do
  unchecked do
    let mut v := 0
    v := horner a s[5] s[6]
    v := rational a v (extra s 72 s[cache 4])
    v := rational a v (unitPair s[delta] s[cache 2] s[cache 3])
    v := rational a v (unitPair s[delta] s[cache 0] s[cache 1])
    v := rational a (horner a (horner a v s[64]) s[63]) (aggregate s 65)
    v := rational a v (extra s 69 s[71])
    v := rational a (horner a v s[7]) (aggregate s 48)
    v := rational a v (aggregate s 52)
    v := rational a v (aggregate s 56)
    v := rational a v (extra s 60 s[62])
    v := horner a v (mul s[2] s[4])
    v := horner a v (mul s[1] s[3])
    v := horner a v s[0]
    return reduce v

def upper (s : Array Nat)
    (layer a : Nat) : View Nat := adder_do
  let mut v := 0
  -- The circuit calls these four layers in descending order.
  if wlt 2 layer == 1 then
    if layer == 4 then
      v ← layer4 s a
    else
      v ← layer3 s a
  else
    if layer == 2 then
      v ← layer2 s a
    else
      v ← layer1 s a
  return v

def vectors (input : Array Nat) : View (Array Nat) := adder_do
  unchecked do
    let mut s := input
    for i in [0:5] do
      let j := choose (wiszero i) 8 (3+9*i)
      let mut v := s[j]
      for k in [0:9] do
        let active := wlt 0 k &&& (wlt 0 i ||| wlt 5 k)
        v := horner s[beta] v (active*s[j+9-k])
      s[cache i] := reduce v
    return s

-- Reassemble any record spanning a ROM word boundary. The ten buckets
-- vary in arity, magnitude width and sign. Offsets are local to the table.
@[plain_fn] def termWord (i : Nat) := terms[i]!

@[adder_pure] def record (pos : Nat) :=
  let i := pos >>> 5
  let shift := 8*(pos &&& 31)
  (termWord i <<< shift) ||| (termWord (i+1) >>> (256-shift))

def relations (input : Array Nat) : View (Array Nat) := adder_do
  unchecked do
    let mut s := input
    s[gates 29] := 0x380000000000000000000000000
    s[gates 30] := 0x37ffe4000000000000000000000
    s[gates 77] := 0x7800000100000000
    -- The first four buckets are linear. The remaining six carry a
    -- second column index. Width counts only the magnitude bytes.
    let sizes : Array Nat := #[68, 4, 6, 59, 328, 16, 14, 30, 113, 48]
    let widths : Array Nat := #[1, 2, 16, 1, 1, 2, 4, 16, 1, 4]
    let mut pos := 0
    for i in [0:10] do
      let quad := wlt 3 i
      let stride := 2+quad+widths[i]
      let neg := weq i 3 ||| wlt 7 i
      let low := 256-8*stride
      let bits := (1 <<< (8*widths[i]))-1
      for _ in [0:(sizes[i] &&& 511)] do
        let r := record pos
        let j := gates (r >>> 248)
        let c := (r >>> low) &&& bits
        let x := s[(r >>> 240) &&& 255]
        let y := 1 + quad*(s[(r >>> 232) &&& 255]-1)
        s[j] := reduce (s[j] + mul (choose neg (p-c) c) (mul x y))
        pos := pos+stride
    return s

structure Limbs where
  low : Nat
  high : Nat

@[adder_pure] def memoryHigh (s : Array Nat)
    (time value : Limbs) :=
  mul s[mem 2]! time.low + mul s[mem 3]! time.high +
  mul s[mem 4]! value.low + mul s[mem 5]! value.high

@[adder_pure] def memoryLow (s : Array Nat)
    (space : Nat)
    (addr : Limbs) :=
  s[mem 6]! + space + mul s[mem 0]! addr.low + mul s[mem 1]! addr.high

@[adder_pure] def limbs (s : Array Nat)
    (i : Nat) : Limbs := ⟨s[i]!, s[i+1]!⟩

def memoryRows (s : Array Nat) : View (Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat) := adder_do
  unchecked do
    let a := memoryLow s 0 ⟨s[4], 0⟩
    let b := memoryLow s s[9] (limbs s 10)
    let c := memoryLow s s[16] (limbs s 17)
    let pc := s[mem 6]+2
    let t := limbs s 24
    let v0 := (a + memoryHigh s (limbs s 0) (limbs s 2))
    let v1 := (b + memoryHigh s (limbs s 5) (limbs s 7))
    let v2 := (a + memoryHigh s t (limbs s 2))
    let v3 := (b + s[mem 2] + memoryHigh s t (limbs s 7))
    let v4 := (c + memoryHigh s (limbs s 12) (limbs s 14))
    let v5 := (pc + memoryHigh s t (limbs s 22))
    let v6 := (c + 2*s[mem 2] + memoryHigh s t (limbs s 19))
    let v7 := (pc + memoryHigh s (limbs s 28) (limbs s 26))
    return (v0, v1, v2, v3, v4, v5, v6, v7)

def baseCache (input : Array Nat) : View (Array Nat) := adder_do
  unchecked do
    let (v0, v1, v2, v3, v4, v5, v6, v7) ← memoryRows input
    let mut s := input
    s[cache 0] := reduce v0
    s[cache 1] := reduce v1
    s[cache 2] := reduce v2
    s[cache 3] := reduce v3
    s[cache 4] := reduce v4
    s[cache 5] := reduce v5
    s[cache 6] := reduce v6
    s[cache 7] := reduce v7
    return s

def virtuals (input : Array Nat) : View (Array Nat) := adder_do
  unchecked do
    let mut s := input
    let starts : Array Nat := #[0, 5, 12]
    for i in [0:3] do
      let j := starts[i]
      let carry := s[90+i]
      s[cache 8+2*i] := reduce (2*p + s[j] + 524288*carry - s[24] - i)
      s[cache 9+2*i] := reduce (2*p + 524288 + s[j+1] - s[25] - carry)
    let mut opcode := 2*s[16] + s[9]
    for i in [0:17] do
      opcode := 2*opcode + s[59-i]
    let mut v := horner s[beta] 46 opcode
    for i in [0:5] do
      v := horner s[beta] v s[42-i]
    let x := s[beta]

    let mut setup := 0
    for i in [0:10] do
      setup := horner s[beta] setup s[105-i]

    -- Virtual polynomials for range checks and aligned memory addresses.
    let mut sum := 0
    let mut zeros := 1
    let mut lo := 0
    let mut r16 := 0
    let mut r19 := 0
    for i in [0:22] do
      sum := sum + (s[point i] <<< i)
      zeros := mul zeros (p+1-s[point 21-i])
      lo := lo + weq i 13*sum
      r16 := r16 + weq i 5*zeros + weq i 15*(mul sum r16-r16)
      r19 := r19 + weq i 2*zeros + weq i 18*(mul sum r19-r19)
    let mut high := 0
    for i in [0:8] do
      high := high + (s[point 14+i] <<< i)
    s[cache 14] := reduce (horner x (horner x (horner x v s[4]) s[23]) s[22])
    s[cache 15] := reduce setup
    s[cache 16] := r16
    s[cache 17] := r19
    s[cache 18] := reduce (4*lo)
    s[cache 19] := reduce high
    return s

def baseGates (s : Array Nat)
    (a : Nat) : View Nat := adder_do
  unchecked do
    let mut v := 0
    for i in [0:79] do
      v := horner a v s[gates i]
    let d := s[delta]
    v := rational a v (merge ⟨s[21], d+s[cache 14]⟩ ⟨p-s[95], d+s[cache 15]⟩)
    v := horner a v s[cache 13]
    v := rational a v (unitPair d s[cache 11] s[cache 12])
    v := rational a v (unitPair d s[cache 9] s[cache 10])
    v := rational a v (unitPair d s[29] s[cache 8])
    v := rational a v (merge ⟨1, d+s[28]⟩ ⟨p-s[94], d+s[cache 17]⟩)
    v := horner a v s[27]
    let left : Array Nat := #[18, 11, 72, 66, 20, 83]
    let right : Array Nat := #[26, 17, 10, 23, 65, 19]
    for i in [0:6] do
      v := rational a v (unitPair d s[left[i]] s[right[i]])
    v := rational a v (merge ⟨1, d+s[82]⟩ ⟨p-s[93], d+s[cache 16]⟩)
    for i in [0:41] do
      v := horner a v s[gates 79+i]
    let lo := memoryLow s 1 (limbs s (cache 18))
    let hi := lo+256*s[mem 1]
    v := horner a v (mul (lo+memoryHigh s (limbs s 32) (limbs s 30))
                          (hi+memoryHigh s (limbs s 36) (limbs s 34)))
    v := horner a v (mul lo hi)
    for i in [0:4] do
      v := horner a v (mul s[cache 6-2*i] s[cache 7-2*i])
    return reduce (horner a v s[21])

end Airbender
