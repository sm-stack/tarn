/- Falcon-512 verification with ZKNOX Keccak-CTR and a prepared public key.
   The caller must authenticate the key and bind the message. -/
import Adder.Swar
import Tables
open Adder.Surface Adder.Swar
open Adder.Surface.View
open Adder.Surface.WordOps
set_option adder.coreOnly true

@[adder_pure] private abbrev sigBound : Nat := 34034726
@[adder_pure] private abbrev rejectBound : Nat := 61445
@[adder_pure] private abbrev invN : Nat := 12265
@[adder_pure] private abbrev halfQ : Nat := 6144
@[adder_pure] private abbrev saltBytes : Nat := 40
@[adder_pure] private abbrev u16Mask : Nat := 0xffff
@[adder_pure] private abbrev degree : Nat := 512

packedLayout! FalconHeader [
  len : u32, key : bytes 1024, nonpayable, salt : bytes 40,
  slice message : len max < 65536, rest payload] <

@[adder_pure] private abbrev modulus : Nat := 12289

-- The stage geometry keeps all four indices inside the 512-word buffer.
private def forwardStep (input : Array Nat) (j shift : Nat) : View (Array Nat) := adder_do
  let mut a := input
  unchecked do
    let d := 1 <<< shift
    let g := j >>> shift
    let t := pairs[(128 + j) >>> shift]
    let z := t &&& u16Mask
    let l := (t >>> 16) &&& u16Mask
    let r := t >>> 32
    let i := j + 3*(g <<< shift)
    let b := i + d
    let c := b + d
    let e := c + d
    let u := a[i]
    let v := a[b]
    let w := Adder.wmulmod a[c] z modulus
    let x := Adder.wmulmod a[e] z modulus
    let p := Adder.wmulmod (v+x) l modulus
    let q := Adder.wmulmod (v+modulus-x) r modulus
    a[i] := (u+w+p) % modulus
    a[b] := (u+w+modulus-p) % modulus
    a[c] := (u+modulus-w+q) % modulus
    a[e] := (u+2*modulus-w-q) % modulus
    return a

private def inverseStep (input : Array Nat) (j shift : Nat) : View (Array Nat) := adder_do
  let mut a := input
  unchecked do
    let d := 1 <<< shift
    let g := j >>> shift
    let t := pairs[(255 - j) >>> shift]
    let z := t &&& u16Mask
    let l := t >>> 32
    let r := (t >>> 16) &&& u16Mask
    let i := j + 3*(g <<< shift)
    let b := i + d
    let c := b + d
    let e := c + d
    let u := a[i]
    let v := a[b]
    let w := a[c]
    let x := a[e]
    let p := Adder.wmulmod (v+modulus-u) l modulus
    let q := Adder.wmulmod (x+modulus-w) r modulus
    a[i] := (u+v+w+x) % modulus
    a[b] := (p+q) % modulus
    a[c] := Adder.wmulmod (w+x+2*modulus-u-v) z modulus
    a[e] := Adder.wmulmod (q+modulus-p) z modulus
    return a

private def verifyBody (len key salt payload : Nat) : View (List Nat) := adder_do
  -- Check each packed group before decoding.
  for i in [0:32] do
    let packed ← View.loadWord (Adder.wadd key (Adder.wmul 32 i))
    let valid := inRange16 modulus packed
    require! valid != 0

  unchecked do
    -- One sign bit, seven low bits, then unary high bits, MSB first.
    let mut a := Array.replicate degree 0
    let mut bit := payload * 8
    let mut norm := 0
    for i in [0:degree] do
      let x := (← View.loadWord (Adder.wshr 3 bit)) <<< (bit &&& 7)
      let hi := Adder.wclz (x <<< 8)
      require! hi < 16
      let mag := (hi <<< 7) + ((x <<< 1) >>> 249)
      let negative := (x >>> 255) != 0
      require! !(negative && mag == 0)
      bit := bit + 9 + hi
      norm := norm + mag * mag
      a[i] := if negative then modulus - mag else mag
    require! ((bit + 7) >>> 3) == (← View.calldataLength)
    require! ((← View.loadWord (Adder.wshr 3 bit)) <<< (bit &&& 7)) == 0
    require! norm <= sigBound

    -- Two Cooley-Tukey stages per pass. Insert two zero bits at
    -- shift in j. The four addresses differ only in these two bits.
    for stage in [0:4] do
      let shift := 7 - 2*stage
      for j in [0:128] do
        a ← forwardStep a j shift

    -- Fuse the ninth stage with h multiplication and the first inverse
    -- stage. The high halfword is the negated inverse twiddle.
    for j in [0:256] do
      let i := j*2
      let t := lastStage[j]
      let u := a[i]
      let v := Adder.wmulmod a[i + 1] (t &&& u16Mask) modulus
      let p := Adder.wmulmod (u+v) (Adder.wshr 240 (← View.loadWord (Adder.wadd key (Adder.wmul 2 i)))) modulus
      let q := Adder.wmulmod (u+modulus-v) (Adder.wshr 240 (← View.loadWord (Adder.wadd (Adder.wadd key (Adder.wmul 2 i)) 2))) modulus
      a[i] := (p+q) % modulus
      a[i + 1] := Adder.wmulmod (q+modulus-p) (t >>> 16) modulus

    -- Paired Gentleman-Sande stages in reverse order. Mirror each
    -- stage (exponents sum to 512), swap children and reverse each
    -- difference to absorb the minus sign in the reciprocal.
    for stage in [0:4] do
      let shift := 1 + 2*stage
      for j in [0:128] do
        a ← inverseStep a j shift

    -- Consume accepted samples in order, folding inverse scaling into s1.
    let seed ← View.keccakBytes salt (Adder.wadd saltBytes len)
    let mut used := 0
    for counter in [0:64] do
      let digest ← keccak (seed, Bytes8.counter counter)
      for j in [0:16] do
        if used >= degree then break
        let x := lane16 digest j
        if x < rejectBound then
          let prod := Adder.wmulmod a[used] invN modulus
          let r := (x + modulus - prod) % modulus
          let s := if r > halfQ then modulus-r else r
          norm := norm + s*s
          used := used + 1
      if used == degree then break
    require! used == degree
    if norm > sigBound then return [0] else return [1]

/-- A prepared public key, salt and length-prefixed message followed by
    the minimal Falcon compressed coefficient stream. -/
def verify : View (List Nat) :=
  FalconHeader.parse fun h => verifyBody h.len h.key h.salt h.payload
