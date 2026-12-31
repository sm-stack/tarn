/- Falcon-512 verification with ZKNOX Keccak-CTR and a prepared public key.
   The caller must authenticate the key and bind the message. -/
import Tarn
import Tarn.Swar
import Tables
open Tarn.Surface Tarn.Swar
open Tarn.Surface.Pure
open Tarn.Surface.WordOps

private abbrev sigBound : Nat := 34034726
private abbrev rejectBound : Nat := 61445
private abbrev invN : Nat := 12265
private abbrev halfQ : Nat := 6144
private abbrev saltBytes : Nat := 40
private abbrev u16Mask : Nat := 0xffff
private abbrev degree : Nat := 512

packedLayout! FalconHeader [
  len : u32, key : bytes 1024, nonpayable, salt : bytes 40,
  slice message : len max < 65536, rest payload] <

private abbrev modulus : Nat := 12289

-- The stage geometry keeps all four indices inside the 512-word buffer.
private def forwardStep (input : Array Nat) (j shift : Nat) : Pure (Array Nat) := tarn_do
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
    let w := Tarn.wmulmod a[c] z modulus
    let x := Tarn.wmulmod a[e] z modulus
    let p := Tarn.wmulmod (v+x) l modulus
    let q := Tarn.wmulmod (v+modulus-x) r modulus
    a[i] := (u+w+p) % modulus
    a[b] := (u+w+modulus-p) % modulus
    a[c] := (u+modulus-w+q) % modulus
    a[e] := (u+2*modulus-w-q) % modulus
    return a

private def inverseStep (input : Array Nat) (j shift : Nat) : Pure (Array Nat) := tarn_do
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
    let p := Tarn.wmulmod (v+modulus-u) l modulus
    let q := Tarn.wmulmod (x+modulus-w) r modulus
    a[i] := (u+v+w+x) % modulus
    a[b] := (p+q) % modulus
    a[c] := Tarn.wmulmod (w+x+2*modulus-u-v) z modulus
    a[e] := Tarn.wmulmod (q+modulus-p) z modulus
    return a

private def verifyBody (len key salt payload : Nat) : Pure (List Nat) := tarn_do
  -- Check each packed group before decoding.
  for i in [0:32] do
    let packed ← Pure.loadWord (Tarn.wadd key (Tarn.wmul 32 i))
    let valid := inRange16 modulus packed
    require! valid != 0

  unchecked do
    -- One sign bit, seven low bits, then unary high bits, MSB first.
    let mut a := Array.replicate degree 0
    let mut bit := payload * 8
    let mut norm := 0
    for i in [0:degree] do
      let x := (← Pure.loadWord (Tarn.wshr 3 bit)) <<< (bit &&& 7)
      let hi := Tarn.wclz (x <<< 8)
      require! hi < 16
      let mag := (hi <<< 7) + ((x <<< 1) >>> 249)
      let negative := (x >>> 255) != 0
      require! !(negative && mag == 0)
      bit := bit + 9 + hi
      norm := norm + mag * mag
      a[i] := if negative then modulus - mag else mag
    require! ((bit + 7) >>> 3) == (← Pure.calldataLength)
    require! ((← Pure.loadWord (Tarn.wshr 3 bit)) <<< (bit &&& 7)) == 0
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
      let v := Tarn.wmulmod a[i + 1] (t &&& u16Mask) modulus
      let p := Tarn.wmulmod (u+v) (Tarn.wshr 240 (← Pure.loadWord (Tarn.wadd key (Tarn.wmul 2 i)))) modulus
      let q := Tarn.wmulmod (u+modulus-v) (Tarn.wshr 240 (← Pure.loadWord (Tarn.wadd (Tarn.wadd key (Tarn.wmul 2 i)) 2))) modulus
      a[i] := (p+q) % modulus
      a[i + 1] := Tarn.wmulmod (q+modulus-p) (t >>> 16) modulus

    -- Paired Gentleman-Sande stages in reverse order. Mirror each
    -- stage (exponents sum to 512), swap children and reverse each
    -- difference to absorb the minus sign in the reciprocal.
    for stage in [0:4] do
      let shift := 1 + 2*stage
      for j in [0:128] do
        a ← inverseStep a j shift

    -- Consume accepted samples in order, folding inverse scaling into s1.
    let seed ← Pure.keccakBytes salt (Tarn.wadd saltBytes len)
    let mut used := 0
    for counter in [0:64] do
      let digest ← keccak (seed, Bytes8.counter counter)
      for j in [0:16] do
        if used >= degree then break
        let x := lane16 digest j
        if x < rejectBound then
          let prod := Tarn.wmulmod a[used] invN modulus
          let r := (x + modulus - prod) % modulus
          let s := if r > halfQ then modulus-r else r
          norm := norm + s*s
          used := used + 1
      if used == degree then break
    require! used == degree
    if norm > sigBound then return [0] else return [1]

/-- A prepared public key, salt and length-prefixed message followed by
    the minimal Falcon compressed coefficient stream. -/
def verify : Pure (List Nat) :=
  FalconHeader.parse fun h => verifyBody h.len h.key h.salt h.payload

/-- The packed verifier runs without reading or changing account state. -/
def dispatch : Tx (List Nat) := Tarn.Tx.View.toTx (liftM verify)

plain_kernel dispatch
