import Adder.Prelude
open Adder.Surface
open Adder.Surface.View hiding foldRange mapRange

set_option adder.coreOnly true
set_option adder.closedFrames true

-- The selectorless leanxmss_test wire format. le32 uses ByteSwap.le32.
packedLayout! Proof [
  nonpayable, root : bytes 18, param : bytes 18, message : bytes 36,
  index : le32, randomizer : bytes 18,
  group values : 72 * 18, group siblings : 32 * 18] exact

-- 00 || length || "leanXMSS:n18:h32:w4v72T147"
abbrev frame : BytesN 28 :=
  ⟨0x001a6c65616e584d53533a6e31383a6833323a77347637325431343700000000⟩

-- Pair adjacent base-4 digits, then nibbles. The largest byte sum is
-- 12 and the largest total is 216, so the product has no byte carries.
open scoped Adder.Surface.WordOps in
@[adder_pure] def digitSum (digits : Nat) : Nat :=
  let pairs := 0x333333333333333333333333333333333333
  let nibbles := 0x0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
  let x := (digits &&& pairs) + ((digits >>> 2) &&& pairs)
  let y := (x &&& nibbles) + ((x >>> 4) &&& nibbles)
  ((y * 0x010101010101010101010101010101010101) >>> 136) &&& 255

-- The first word is P || layer (0) || tree (0) || type || keypair.
-- The last eight address bytes encode chain number and position.
-- Complementing the digest turns each digit d into a step count 3 - d.
-- The four cases share the tail of the walk, ending at position 3.
def endpoint [ChainCtx] (base counts i value : Nat) : Nat :=
  let steps := (counts >>> (142 - 2*i)) &&& 3
  let step := fun j v =>
    digest Adder.oracleCall (base, Bytes7.ofU32 i, Adder.Surface.UInt8.ofNat j, high18 v)
  let last := fun v => step 2 v
  let two := fun v => last (step 1 v)
  if steps = 0 then value else
  if steps = 1 then last value else
  if steps = 2 then two value else two (step 0 value)

-- Adder accepts up to 64 elements per packed array. Concatenate
-- two halves in the same Keccak preimage, with no intermediate hash.
def chains (cd : Call) (base counts pos offset : Nat) :=
  letI : ChainCtx := ⟨cd.chain⟩
  mapRange 36 fun j =>
    let i := offset + j
    high18 (endpoint base counts i (cd (pos + 18*i)))

def leaf (cd : Call) (base counts pos : Nat) : Nat :=
  digest cd (base ||| (1 <<< 32), Bytes8.zero,
    chains cd base counts pos 0, chains cd base counts pos 36)

-- Bit i orders the children. The address authenticates level i+1
-- and the parent index, starting at the least significant bit.
def parent [ChainCtx] (base index i node sibling : Nat) : Nat :=
  let right := (index &&& (1 <<< i)) != 0
  let l := if right then sibling else node
  let r := if right then node else sibling
  digest Adder.oracleCall (base, Bytes8.tree (i+1) index, high18 l, high18 r)

def climb (cd : Call) (base index pos start : Nat) : Nat :=
  letI : ChainCtx := ⟨cd.chain⟩
  foldRange 0 32 start fun i node =>
    parent base index i node (cd (pos + 18*i))

def verify : View (List Nat) :=
  Proof.parse fun p =>
    Adder.Core.seq (m := View) context fun cd =>
    let root := high18 (cd p.root)
    let param := high18 (cd p.param)
    let h := digest cd (high18 (cd p.randomizer), param, root, frame,
      cd p.message, high4 (cd (p.message + 32)), high4 (p.index <<< 224))
    let digits := h >>> 112
    Adder.Core.seq (m := View) (Adder.Core.req (digitSum digits == 147) []) fun _ =>
    let start := leaf cd (param.padded ||| p.index) (Adder.wnot digits) p.valuesOffset
    let tree := param.padded ||| (2 <<< 32)
    let reached := climb cd tree p.index p.siblingsOffset start
    let valid := ((reached ^^^ root.word) >>> 112) == 0
    adder_do
      require! valid
      return [1]
