import Adder.Prelude
open Adder.Surface
open Adder.Surface.View hiding foldRange mapRange

section

abbrev nibbleMask : Nat := 0x0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
abbrev byteMask : Nat := 0x00ff00ff00ff00ff00ff00ff00ff00ff00ff
abbrev laneSum : Nat := 0x000100010001000100010001000100010001
abbrev domain : BytesN 10 := ⟨0x00286c65616e5350484900000000000000000000000000000000000000000000⟩
abbrev params : Nat := 0x4e43533a6e31383a68352e352e31383a6b313661313077313676333654333430

abbrev wotsLeafTag : Nat := 1 <<< 32
abbrev treeTag : Nat := 2 <<< 32
abbrev forsTreeTag : Nat := 3 <<< 32
abbrev forsKeyTag : Nat := 4 <<< 32
abbrev messageTag : Nat := 7 <<< 32

-- The signature starts with an 18-byte randomizer and 16 FORS proofs.
abbrev forsBytes : Nat := 18 + 16 * (11 * 18)
abbrev wotsBytes : Nat := 4 + 36 * 18
abbrev path5Bytes : Nat := 5 * 18
abbrev firstWots : Nat := forsBytes
abbrev firstPath : Nat := firstWots + wotsBytes
abbrev secondWots : Nat := firstPath + path5Bytes
abbrev secondPath : Nat := secondWots + wotsBytes
abbrev thirdWots : Nat := secondPath + path5Bytes
abbrev thirdPath : Nat := thirdWots + wotsBytes
abbrev sigBytes : Nat := thirdPath + 18 * 18
abbrev checksumTarget : Nat := 340
abbrev verifySelector : Nat := 0xf2fd7e98

variable (cd : Call)

-- Nodes are the high 18 bytes of each digest. Hash the children in
-- tree order, authenticating the level and parent index in the address.
def parent (base index pos level node : Nat) : Nat :=
  let right := (index &&& (1 <<< (level - 1))) != 0
  let sibling := cd pos
  let addr := Bytes8.tree level index
  let leftChild := if right then sibling else node
  let rightChild := if right then node else sibling
  digest cd (base, addr, high18 leftChild, high18 rightChild)

def path (height base ix pos leaf : Nat) : Nat :=
  foldRange 0 height leaf fun i node =>
    parent cd base ix (pos + 18*i) (i+1) node

def path5 (base ix pos leaf : Nat) := path cd 5 base ix pos leaf
def path18 (base ix pos leaf : Nat) := path cd 18 base ix pos leaf

-- FORS authenticates one secret per tree. The low ten bits select
-- the leaf, and the tree number occupies the next four bits.
def fors (base index pos : Nat) : Nat :=
  let leaf := digest cd (base, Bytes8.ofU32 index, high18 (cd pos))
  path cd 10 base index (pos + 18) leaf

def treeIndex (digest tree : Nat) : Nat :=
  (tree <<< 10) ||| ((digest >>> (246 - 10 * tree)) &&& 1023)

def forest (base message pos : Nat) : Nat :=
  let nodes := base ||| forsTreeTag
  let keyAddr := base ||| forsKeyTag
  let roots := mapRange 16 fun i =>
    high18 (fors cd nodes (treeIndex message i) (pos + (18 + 198*i)))
  digest cd (keyAddr, Bytes8.zero, roots)

-- Sum the 36 nibbles in parallel. Pair adjacent digits, then bytes,
-- then use a horizontal sum across nine 16-bit lanes.
def checksum (digits : Nat) : Nat :=
  let d := digits >>> 112
  let b := (d &&& nibbleMask) + ((d >>> 4) &&& nibbleMask)
  let c := (b &&& byteMask) + ((b >>> 8) &&& byteMask)
  let total := (c * laneSum) >>> 128
  total &&& 65535

-- Advance each WOTS+ element from its digit through step 14.
def endpoint (base pos digits i : Nat) : Nat :=
  let start := cd (pos + (4 + 18*i))
  let addr := Bytes7.ofU32 i
  foldRange (nibbleAt digits i) 15 start fun step value =>
    digest cd (base, addr, Adder.Surface.UInt8.ofNat step, high18 value)

def wots (base msg pos : Nat) : Nat × Nat :=
  let d := digest cd (base ||| messageTag, Bytes8.zero, high18 msg, high4 (cd pos))
  let sum := checksum d
  let leafAddr := base ||| wotsLeafTag
  let ends := mapRange 36 fun i => high18 (endpoint cd base pos d i)
  (digest cd (leafAddr, Bytes8.zero, ends), sum)

-- The hypertree has layers of heights 5, 5 and 18. Each layer
-- authenticates the preceding root with a 652-byte WOTS+ signature.
def accepts (seed root m0 m1 pos : Nat) : Nat :=
  let d := digest cd (high18 (cd pos), high18 seed, high18 root, domain, params, m0, high4 m1)
  let tree := (d >>> 72) &&& 0x7fffff
  let index := (d >>> 64) &&& 31
  let bottom := seed ||| (tree <<< 40)
  let message := forest cd (bottom ||| index) d pos
  let (first, firstSum) := wots cd (bottom ||| index) message (pos + firstWots)
  let bottomRoot := path5 cd (bottom ||| treeTag) index (pos + firstPath) first
  let middleIndex := tree &&& 31
  let topIndex := tree >>> 5
  let middle := seed ||| (1 <<< 104) ||| (topIndex <<< 40)
  let (second, secondSum) := wots cd (middle ||| middleIndex) bottomRoot (pos + secondWots)
  let middleRoot := path5 cd (middle ||| treeTag) middleIndex (pos + secondPath) second
  let top := seed ||| (2 <<< 104)
  let (third, thirdSum) := wots cd (top ||| topIndex) middleRoot (pos + thirdWots)
  let topRoot := path18 cd (top ||| treeTag) topIndex (pos + thirdPath) third
  (firstSum == checksumTarget && secondSum == checksumTarget && thirdSum == checksumTarget && (high18 topRoot).padded == root).toNat

end

-- The ABI head and the dynamic bytes object are independently addressed.
-- The reference allows gaps, overlapping offsets and trailing bytes.
packedLayout! VerifyHead [
  nonpayable, tag : u32 == verifySelector, args : bytes 160] <=
packedLayout! Signature from 4 + offset max < 0x10000000000000000 [
  len : u256, slice data : len max < 0x10000000000000000] <=

def verify (seed root m0 m1 offset : Nat) : View (List Nat) :=
  VerifyHead.parse fun _ => Signature.parse offset fun sig => do
    let valid := sig.len == sigBytes && (seed <<< 144) == 0 && (m1 <<< 32) == 0
    let cd ← context
    return [if valid then accepts cd seed root m0 m1 sig.data else 0]

private def manualVerify (seed root m0 m1 offset : Nat) : View (List Nat) := do
  let size ← calldataLength
  require! (← callValue) == 0
  require! (← readU32 0) == verifySelector
  require! size >= 164
  require! offset < 2^64
  require! offset + 35 < size
  let len ← loadWord (offset + 4)
  require! len < 2^64
  require! offset + len + 36 <= size
  let valid := len == sigBytes && (seed <<< 144) == 0 && (m1 <<< 32) == 0
  let cd ← context
  return [if valid then accepts cd seed root m0 m1 (offset + 36) else 0]

theorem verify_layout_eq (seed root m0 m1 offset : Nat) (cd : Call) :
    verify seed root m0 m1 offset cd = manualVerify seed root m0 m1 offset cd := by
  have stop (k : Unit → May (List Nat)) : (throw [] >>= k) = throw [] := rfl
  have add (a b : Nat) : a + b = Adder.wadd a b := rfl
  simp only [verify, VerifyHead.parse, Signature.parse, manualVerify, readU32, View.runBind,
    View.runPure, View.runIf, View.runThrow, View.loadWord, View.callValue, View.calldataLength,
    View.context, pure_bind, stop, ge_iff_le, add, show 2^64 = (18446744073709551616 : Nat) by rfl]
  generalize hlen : cd (Adder.wadd offset 4) = len
  by_cases inside : Adder.wadd offset 35 < Adder.dataSize cd
  · simp only [decide_eq_true inside, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  by_cases ho : offset < 18446744073709551616
  · by_cases hl : len < 18446744073709551616
    · have short : Adder.dataSize cd < Adder.wadd (Adder.wadd offset len) 36 := by
        unfold Adder.wadd at *
        omega
      simp only [decide_eq_false inside, decide_eq_false (Nat.not_le.mpr short),
        Bool.not_false, ↓reduceIte, ite_self]
    · simp only [decide_eq_false inside, decide_eq_false hl, Bool.not_false, ↓reduceIte]
  · simp only [decide_eq_false ho, Bool.not_false, ↓reduceIte]
