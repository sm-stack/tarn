/- Falcon-512 verification with ZKNOX Keccak-CTR and a prepared public key.
   The caller must authenticate the key and bind the message. -/
import Adder.Swar
import Tables
open Adder.Surface Adder.Swar
open Adder.Surface.View

private abbrev sigBound : Nat := 34034726
private abbrev rejectBound : Nat := 61445
private abbrev invN : Nat := 12265
private abbrev halfQ : Nat := 6144
private abbrev pubKeyBytes : Nat := 1024
private abbrev saltBytes : Nat := 40
private abbrev u16Mask : Nat := 0xffff
private abbrev messageLimit : Nat := 65536
private abbrev degree : Nat := 512

packedLayout! FalconHeader [
  len : u32, key : bytes 1024, nonpayable, salt : bytes 40,
  slice message : len max < 65536, rest payload] <

private def verifyBody (len key salt payload : Nat) : View (List Nat) := do
  -- Check each packed group before decoding.
  for i in [0:32] do
    require! inRange16 Falcon (← loadWord (key + 32*i)) != 0

  -- One sign bit, seven low bits, then unary high bits, MSB first.
  let mut a := Array.replicate degree 0
  let mut bit := payload * 8
  let mut norm := 0
  for i in [0:degree] do
    let x := (← loadWord (bit >>> 3)) <<< (bit &&& 7)
    let hi := leadingZeros (x <<< 8)
    require! hi < 16
    let mag := (hi <<< 7) + ((x <<< 1) >>> 249)
    let negative := (x >>> 255) != 0
    require! !(negative && mag == 0)
    bit := bit + 9 + hi
    norm := norm + mag * mag
    a := a.set! i (if negative then Falcon - mag else mag)
  require! ((bit + 7) >>> 3) == (← calldataLength)
  require! ((← loadWord (bit >>> 3)) <<< (bit &&& 7)) == 0
  require! norm <= sigBound

  -- Two Cooley-Tukey stages per pass. Insert two zero bits at
  -- shift in j. The four addresses differ only in these two bits.
  for stage in [0:4] do
    let shift := 7 - 2*stage
    for j in [0:128] do
      let d := 1 <<< shift
      let g := j >>> shift
      let t := pairs[(128 + j) >>> shift]!
      let z := t &&& u16Mask
      let l := (t >>> 16) &&& u16Mask
      let r := t >>> 32
      let i := j + 3*(g <<< shift)
      let b := i + d
      let c := b + d
      let e := c + d
      let u := a[i]!
      let v := a[b]!
      let w := mulmod a[c]! z Falcon
      let x := mulmod a[e]! z Falcon
      let p := mulmod (v+x) l Falcon
      let q := mulmod (v+Falcon-x) r Falcon
      a := a.set! i ((u+w+p) % Falcon)
      a := a.set! (b) ((u+w+Falcon-p) % Falcon)
      a := a.set! (c) ((u+Falcon-w+q) % Falcon)
      a := a.set! (e) ((u+2*Falcon-w-q) % Falcon)

  -- Fuse the ninth stage with h multiplication and the first inverse
  -- stage. The high halfword is the negated inverse twiddle.
  for j in [0:256] do
    let i := j*2
    let t := lastStage[j]!
    let u := a[i]!
    let v := mulmod a[i+1]! (t &&& u16Mask) Falcon
    let p := mulmod (u+v) (← readU16 (key+2*i)) Falcon
    let q := mulmod (u+Falcon-v) (← readU16 (key+2*i+2)) Falcon
    a := a.set! i ((p+q) % Falcon)
    a := a.set! (i+1) (mulmod (q+Falcon-p) (t >>> 16) Falcon)

  -- Paired Gentleman-Sande stages in reverse order. Mirror each
  -- stage (exponents sum to 512), swap children and reverse each
  -- difference to absorb the minus sign in the reciprocal.
  for stage in [0:4] do
    let shift := 1 + 2*stage
    for j in [0:128] do
      let d := 1 <<< shift
      let g := j >>> shift
      let t := pairs[(255 - j) >>> shift]!
      let z := t &&& u16Mask
      let l := t >>> 32
      let r := (t >>> 16) &&& u16Mask
      let i := j + 3*(g <<< shift)
      let b := i + d
      let c := b + d
      let e := c + d
      let u := a[i]!
      let v := a[b]!
      let w := a[c]!
      let x := a[e]!
      let p := mulmod (v+Falcon-u) l Falcon
      let q := mulmod (x+Falcon-w) r Falcon
      a := a.set! i ((u+v+w+x) % Falcon)
      a := a.set! (b) ((p+q) % Falcon)
      a := a.set! (c) (mulmod (w+x+2*Falcon-u-v) z Falcon)
      a := a.set! (e) (mulmod (q+Falcon-p) z Falcon)

  -- Consume accepted samples in order, folding inverse scaling into s1.
  let seed ← keccakBytes salt (saltBytes + len)
  let mut used := 0
  for counter in [0:64] do
    let digest ← keccak (seed, Bytes8.counter counter)
    for j in [0:16] do
      if used >= degree then break
      let x := lane16 digest j
      if x < rejectBound then
        let prod := mulmod a[used]! invN Falcon
        let r := (x + Falcon - prod) % Falcon
        let s := if r > halfQ then Falcon-r else r
        norm := norm + s*s
        used := used + 1
    if used == degree then break
  require! used == degree
  if norm > sigBound then return [0]
  return [1]

/-- A prepared public key, salt and length-prefixed message followed by
    the minimal Falcon compressed coefficient stream. -/
def verify : View (List Nat) :=
  FalconHeader.parse fun h => verifyBody h.len h.key h.salt h.payload

-- Compare the entire entry, including failures, with its original header.
theorem verify_layout_eq : verify = (do
  let len ← readU32 0
  let key := 4
  require! (← callValue) == 0
  require! len < messageLimit
  let salt := key + pubKeyBytes
  let payload := salt + saltBytes + len
  require! payload < (← calldataLength)
  verifyBody len key salt payload : View (List Nat)) := rfl
