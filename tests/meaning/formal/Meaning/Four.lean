/-
Four functions written twice: as a person would in Lean (`rpow`, `verifyA`,
`sortUnique`, `layer`), and by hand as kernels of `Kernel.lean`'s language.
Each pair is compared on sample calls by `decide`, and `asksAll` is held to
the four kernels and to two that do not ask. The kernels are what a reader
would have to produce; nothing produces them yet, and nothing is compiled
from them.

`rpow` is Solady's. `verifyA` is an incremental tree's `_verify` with the
chain's hash of two words where the library calls Poseidon: what is tried
is the requirement in a turn. `sortUnique` is an insertion sort with its
duplicates dropped, and `layer` one layer of a Merkle check over sorted
positions.

A sample is not a proof that a function is its kernel: that is the
reader's, when there is one.
-/
import Adder.Kernel
import Adder.Surface.Forward

namespace Meaning
open Adder hiding Node Body Compiled
open Adder.Kernel (Node Body Compiled Req Part Out)
/-! ### As a person would write them -/

def RPowOverflow : List Nat := selectorBytes 0x49f7642b
def ValueGreaterThanSnarkScalarField : List Nat := selectorBytes 0x3643ce4f
def WrongMerkleProofPath : List Nat := selectorBytes 0x6a0ff2f8
def MerkleWitnessTooShort : List Nat := selectorBytes 0xd8686529

def rpow (x y b : Nat) : May Nat := kernel_do
  let mut z := wmul b (wiszero y)
  if x ≠ 0 then
    z := wxor b (wmul (wxor b x) (wand y 1))
    let half := wshr 1 b
    let mut x := x
    let mut y := wshr 1 y
    for _ in [0:256] do
      if y = 0 then break
      let xx := wmul x x
      let xxRound := wadd xx half
      if wlt xxRound xx ≠ 0 ∨ wshr 128 x ≠ 0 then throw RPowOverflow
      x := wdiv xxRound b
      if wand y 1 ≠ 0 then
        let zx := wmul z x
        let zxRound := wadd zx half
        if (wxor (wdiv zx x) z ≠ 0 ∨ wlt zxRound zx ≠ 0) ∧ x ≠ 0 then throw RPowOverflow
        z := wdiv zxRound b
      y := wshr 1 y
  return z

def rpowCall (cd : Call) : Outcome := Outcome.of do return [← rpow (cd 0) (cd 32) (cd 64)]

/-- `leaf, root, depth`, then `depth` siblings and `depth` path bits. -/
def verifyA (cd : Call) : May Nat := kernel_do
  let leaf := cd 0
  let root := cd 32
  let depth := cd 64
  if leaf ≥ P then throw ValueGreaterThanSnarkScalarField
  let mut hash := leaf
  for i in [0:depth] do
    let sibling := cd (wadd 96 (wmul 32 i))
    let index := cd (wadd (wadd 96 (wmul 32 depth)) (wmul 32 i))
    if sibling ≥ P then throw ValueGreaterThanSnarkScalarField
    if index ≠ 1 ∧ index ≠ 0 then throw WrongMerkleProofPath
    if index = 0 then
      hash := keccak cd [hash, sibling]
    else
      hash := keccak cd [sibling, hash]
  return if hash = root then 1 else 0

def verifyACall (cd : Call) : Outcome := Outcome.of do return [← verifyA cd]

/-- `n`, then `n` words: sorted, each kept once. Gives how many, and their hash. -/
def sortUnique (cd : Call) : List Nat := Id.run kernel_do
  let n := cd 0
  let mut raw := Array.replicate n 0
  for i in [0:n] do
    raw := raw.set! i (cd (wadd 32 (wmul 32 i)))
  for i in [1:n] do
    let key := raw[i]!
    let mut j := i
    for _ in [0:i] do
      if ¬(j > 0 ∧ raw[j - 1]! > key) then break
      raw := raw.set! j raw[j - 1]!
      j := j - 1
    raw := raw.set! j key
  let mut nUnique := 0
  for i in [0:n] do
    if i = 0 ∨ raw[i]! ≠ raw[i - 1]! then
      nUnique := nUnique + 1
  let mut pos := Array.replicate nUnique 0
  let mut u := 0
  for i in [0:n] do
    if i = 0 ∨ raw[i]! ≠ raw[i - 1]! then
      pos := pos.set! u raw[i]!
      u := u + 1
  return [nUnique, keccakBytes cd (pos.toList.flatMap (lowBytes 32))]

def sortUniqueCall (cd : Call) : Outcome := .returns (sortUnique cd)

def node (cd : Call) (left right : Nat) : Nat := keccakBytes cd ((wordBytes left).take 26 ++ (wordBytes right).take 26)

/-- `len, nWitness`, then `len` positions, `len` hashes and the witnesses,
    26 bytes each: one layer up. -/
def layer (cd : Call) : May (List Nat) := kernel_do
  let len := cd 0
  let nWitness := cd 32
  let mut pos := Array.replicate len 0
  let mut hash := Array.replicate len 0
  for i in [0:len] do
    pos := pos.set! i (cd (wadd 64 (wmul 32 i)))
  for i in [0:len] do
    hash := hash.set! i (cd (wadd (wadd 64 (wmul 32 len)) (wmul 32 i)))
  let mut wCur := wadd 64 (wmul 64 len)
  let wEnd := wadd wCur (wmul nWitness 26)
  let mut outLen := 0
  let mut i := 0
  for _ in [0:len] do
    if i ≥ len then break
    let idx0 := pos[i]!
    let hash0 := hash[i]!
    let mut parent := 0
    if i + 1 < len ∧ wxor idx0 1 = pos[i + 1]! then
      parent := node cd hash0 hash[i + 1]!
      i := i + 2
    else
      if wCur ≥ wEnd then throw MerkleWitnessTooShort
      let wit := cd wCur
      wCur := wadd wCur 26
      if wand idx0 1 = 0 then
        parent := node cd hash0 wit
      else
        parent := node cd wit hash0
      i := i + 1
    pos := pos.set! outLen (wshr 1 idx0)
    hash := hash.set! outLen parent
    outLen := outLen + 1
  return [outLen, wCur, keccakBytes cd ((pos.toList.take outLen).flatMap (lowBytes 32)),
    keccakBytes cd ((hash.toList.take outLen).flatMap (lowBytes 32))]

def layerCall (cd : Call) : Outcome := Outcome.of (layer cd)

/-! ### As kernels, by hand -/

abbrev Build := StateM (Array Node)

def emit (n : Node) : Build Nat := modifyGet fun a => (a.size, a.push n)
def op (o : Op) (args : List Nat) : Build Nat := emit (.op o args)
def num (c : Nat) : Build Nat := emit (.num c)
def wv (j : Nat) : Build Nat := emit (.wvar j)
def ite (c x y : Nat) : Build Nat := emit (.ite c x y)
def nodesOf (b : Build α) : α × List Node := let r := b.run #[]; (r.1, r.2.toList)

/-- A body from a builder that gives its `next`, `anext`, requirements and `stop`. -/
def body (b : Build (List Nat × List Nat × List Req × Option Nat)) : Body :=
  let r := nodesOf b
  { nodes := r.2, next := r.1.1, anext := r.1.2.1, requires := r.1.2.2.1, stop := r.1.2.2.2 }

/-- rpow's turn. Words: x, y, z, half, b. -/
def rpowBody : Body := body do
  let x ← wv 0; let y ← wv 1; let z ← wv 2; let half ← wv 3; let b ← wv 4
  let brk ← op .iszero [y]
  let xx ← op .mul [x, x]
  let xxRound ← op .add [xx, half]
  let bad1 ← op .or [← op .lt [xxRound, xx], ← op .shr [← num 128, x]]
  let x' ← op .div [xxRound, b]
  let odd ← op .and [y, ← num 1]
  let zx ← op .mul [z, x']
  let zxRound ← op .add [zx, half]
  let bad2 ← op .or [← op .xor [← op .div [zx, x'], z], ← op .lt [zxRound, zx]]
  let z' ← ite odd (← op .div [zxRound, b]) z
  let y' ← op .shr [← num 1, y]
  let ok1 ← op .or [brk, ← op .iszero [bad1]]
  let ok2 ← op .or [brk, ← op .or [← op .iszero [odd], ← op .or [← op .iszero [bad2], ← op .iszero [x']]]]
  return ([← ite brk x x', ← ite brk y y', ← ite brk z z', half, b], [],
    [.nonzero ok1 RPowOverflow [], .nonzero ok2 RPowOverflow []], some brk)

def rpowKernel : Compiled :=
  let r := nodesOf do
    let x ← emit (.word 0); let y ← emit (.word 32); let b ← emit (.word 64)
    let z0 ← op .mul [b, ← op .iszero [y]]
    let zInit ← op .xor [b, ← op .mul [← op .xor [b, x], ← op .and [y, ← num 1]]]
    let half ← op .shr [← num 1, b]
    let y1 ← op .shr [← num 1, y]
    let l ← emit (.loop 0 (← num 256) [x, y1, zInit, half, b] [] (.word 2))
    let out ← ite x l z0
    return (out, x, l)
  { nodes := r.2, outs := [r.1.1], bodies := [rpowBody], requires := [.ranIf r.1.2.1 r.1.2.2] }

/-- The tree's turn. Words: hash, depth. -/
def verifyABody : Body := body do
  let hash ← wv 0; let depth ← wv 1; let r ← wv 2
  let i ← op .sub [depth, r]
  let off ← op .mul [← num 32, i]
  let sibling ← emit (.read (← op .add [← num 96, off]))
  let index ← emit (.read (← op .add [← op .add [← num 96, ← op .mul [← num 32, depth]], off]))
  let ok1 ← op .lt [sibling, ← num P]
  let ok2 ← op .or [← op .eq [index, ← num 1], ← op .iszero [index]]
  let h0 ← emit (.keccak [hash, sibling])
  let h1 ← emit (.keccak [sibling, hash])
  return ([← ite index h1 h0, depth], [],
    [.nonzero ok1 ValueGreaterThanSnarkScalarField [], .nonzero ok2 WrongMerkleProofPath []], none)

def verifyAKernel : Compiled :=
  let r := nodesOf do
    let leaf ← emit (.word 0); let root ← emit (.word 32); let depth ← emit (.word 64)
    let okLeaf ← op .lt [leaf, ← num P]
    let l ← emit (.loop 0 depth [leaf, depth] [] (.word 0))
    return (← op .eq [l, root], okLeaf, l)
  { nodes := r.2, outs := [r.1.1], bodies := [verifyABody],
    requires := [.nonzero r.1.2.1 ValueGreaterThanSnarkScalarField [], .ran r.1.2.2] }

/-- An array filled from the call's data. Words: n, base. Array: a. -/
def fillBody : Body := body do
  let n ← wv 0; let base ← wv 1; let r ← wv 2
  let a ← emit (.avar 0)
  let i ← op .sub [n, r]
  let v ← emit (.read (← op .add [base, ← op .mul [← num 32, i]]))
  return ([n, base], [← emit (.aset a i v)], [], none)

/-- The sort's inner loop: entries above the key move up. Words: j, key. Array: raw. -/
def shiftBody : Body := body do
  let j ← wv 0; let key ← wv 1
  let raw ← emit (.avar 0)
  let jm ← op .sub [j, ← num 1]
  let below ← emit (.aget raw jm)
  let cond ← op .and [← op .lt [← num 0, j], ← op .lt [key, below]]
  let moved ← emit (.aset raw j below)
  return ([← ite cond jm j, key], [← emit (.aite cond moved raw)], [], some (← op .iszero [cond]))

/-- The sort's outer loop, bodies 0 and 1 before it. Words: n. Array: raw. -/
def sortBody : Body := body do
  let n ← wv 0; let r ← wv 1
  let raw ← emit (.avar 0)
  let i ← op .sub [n, r]
  let key ← emit (.aget raw i)
  let j ← emit (.loop 1 i [i, key] [raw] (.word 0))
  let shifted ← emit (.loop 1 i [i, key] [raw] (.arr 0))
  return ([n], [← emit (.aset shifted j key)], [], none)

/-- Whether entry `i` of a sorted array is the first of its value. -/
def isNew (raw i : Nat) : Build Nat := do
  let here ← emit (.aget raw i)
  let before ← emit (.aget raw (← op .sub [i, ← num 1]))
  op .or [← op .iszero [i], ← op .iszero [← op .eq [here, before]]]

/-- Words: n, nUnique. Array: raw. -/
def countBody : Body := body do
  let n ← wv 0; let nUnique ← wv 1; let r ← wv 2
  let raw ← emit (.avar 0)
  let fresh ← isNew raw (← op .sub [n, r])
  return ([n, ← op .add [nUnique, fresh]], [raw], [], none)

/-- Words: n, u. Arrays: raw, pos. -/
def keepBody : Body := body do
  let n ← wv 0; let u ← wv 1; let r ← wv 2
  let raw ← emit (.avar 0); let pos ← emit (.avar 1)
  let i ← op .sub [n, r]
  let fresh ← isNew raw i
  let kept ← emit (.aset pos u (← emit (.aget raw i)))
  return ([n, ← op .add [u, fresh]], [raw, ← emit (.aite fresh kept pos)], [], none)

def sortUniqueKernel : Compiled :=
  let r := nodesOf do
    let n ← emit (.word 0); let z0 ← num 0
    let raw0 ← emit (.anew n z0)
    let raw ← emit (.loop 0 n [n, ← num 32] [raw0] (.arr 0))
    let count ← ite n (← op .sub [n, ← num 1]) z0
    let sorted ← emit (.loop 2 count [n] [raw] (.arr 0))
    let nUnique ← emit (.loop 3 n [n, z0] [sorted] (.word 1))
    let pos0 ← emit (.anew nUnique z0)
    let pos ← emit (.loop 4 n [n, z0] [sorted, pos0] (.arr 1))
    return [nUnique, ← emit (.hashOf [.arr pos z0 nUnique 32])]
  { nodes := r.2, outs := r.1, bodies := [fillBody, shiftBody, sortBody, countBody, keepBody], requires := [] }

/-- The parent of two nodes: the hash of the first 26 bytes of each. -/
def parentOf (l r : Nat) : Build Nat := emit (.hashOf [.word l 0 26, .word r 0 26])

/-- A layer's turn. Words: i, outLen, wCur, wEnd, len. Arrays: pos, hash. -/
def layerBody : Body := body do
  let i ← wv 0; let outLen ← wv 1; let wCur ← wv 2; let wEnd ← wv 3; let len ← wv 4
  let pos ← emit (.avar 0); let hash ← emit (.avar 1)
  let brk ← op .iszero [← op .lt [i, len]]
  let idx0 ← emit (.aget pos i)
  let hash0 ← emit (.aget hash i)
  let i1 ← op .add [i, ← num 1]
  let paired ← op .and [← op .lt [i1, len], ← op .eq [← op .xor [idx0, ← num 1], ← emit (.aget pos i1)]]
  let hasWit ← op .lt [wCur, wEnd]
  let wit ← emit (.read wCur)
  let pPair ← parentOf hash0 (← emit (.aget hash i1))
  let pLeft ← parentOf hash0 wit
  let pRight ← parentOf wit hash0
  let parent ← ite paired pPair (← ite (← op .and [idx0, ← num 1]) pRight pLeft)
  let iNext ← ite paired (← op .add [i, ← num 2]) i1
  let wNext ← ite paired wCur (← op .add [wCur, ← num 26])
  let pos' ← emit (.aset pos outLen (← op .shr [← num 1, idx0]))
  let hash' ← emit (.aset hash outLen parent)
  let ok ← op .or [brk, ← op .or [paired, hasWit]]
  return ([← ite brk i iNext, ← ite brk outLen (← op .add [outLen, ← num 1]), ← ite brk wCur wNext, wEnd, len],
    [← emit (.aite brk pos pos'), ← emit (.aite brk hash hash')],
    [.nonzero ok MerkleWitnessTooShort []], some brk)

def layerKernel : Compiled :=
  let r := nodesOf do
    let len ← emit (.word 0); let nWitness ← emit (.word 32); let z0 ← num 0
    let empty ← emit (.anew len z0)
    let pos ← emit (.loop 0 len [len, ← num 64] [empty] (.arr 0))
    let hash ← emit (.loop 0 len [len, ← op .add [← num 64, ← op .mul [← num 32, len]]] [empty] (.arr 0))
    let wCur ← op .add [← num 64, ← op .mul [← num 64, len]]
    let wEnd ← op .add [wCur, ← op .mul [nWitness, ← num 26]]
    let st := [z0, z0, wCur, wEnd, len]
    let outLen ← emit (.loop 1 len st [pos, hash] (.word 1))
    let wOut ← emit (.loop 1 len st [pos, hash] (.word 2))
    let posOut ← emit (.loop 1 len st [pos, hash] (.arr 0))
    let hashOut ← emit (.loop 1 len st [pos, hash] (.arr 1))
    return ([outLen, wOut, ← emit (.hashOf [.arr posOut z0 outLen 32]), ← emit (.hashOf [.arr hashOut z0 outLen 32])],
      outLen)
  { nodes := r.2, outs := r.1.1, bodies := [fillBody, layerBody], requires := [.ran r.1.2] }

/-! ### The two, on sample calls -/

/-- A call whose data is these words, on a chain whose hash is some function. -/
def callOf (words : List Nat) : Call where
  data o := ((words.flatMap wordBytes).getD o 0)
  size := 32 * words.length
  value := 0
  chain := { hash := fun bytes => beNat bytes 7 * 1000003 + bytes.length }

def same : Outcome → Outcome → Bool
  | .returns a, .returns b => a == b
  | .reverts a, .reverts b => a == b
  | _, _ => false

def agree (k : Compiled) (f : Call → Outcome) (calls : List (List Nat)) : Bool :=
  calls.all fun ws => same (k.outcome (callOf ws)) (f (callOf ws))

def wad : Nat := 10 ^ 18

def rpowCalls : List (List Nat) :=
  [[0, 0, wad], [0, 5, wad], [2 * wad, 0, wad], [2 * wad, 1, wad], [2 * wad, 10, wad], [3 * wad / 2, 77, wad],
   [wad + 1, 2 ^ 200 + 1, wad], [2 ^ 130, 2, wad], [2 ^ 127, 3, 1], [7, 2 ^ 256 - 1, 1], [10 ^ 30, 9, wad], [5, 3, 0]]

def verifyACalls : List (List Nat) :=
  [[5, 0, 0], [5, 5, 0], [P, 0, 0], [5, 0, 2, 11, 12, 0, 1], [5, 0, 3, 11, 12, 13, 1, 0, 1], [5, 0, 2, P, 12, 0, 1],
   [5, 0, 2, 11, P + 1, 0, 1], [5, 0, 2, 11, 12, 0, 2], [5, 0, 2, 11, P, 2, 0], [5, 0, 3, 11, 12, 13, 1, 1, 7]]

def sortCalls : List (List Nat) :=
  [[0], [1, 9], [2, 9, 9], [2, 9, 3], [5, 4, 1, 3, 1, 4], [7, 7, 6, 5, 4, 3, 2, 1], [6, 2, 2, 2, 2, 2, 2],
   [8, 0, 5, 0, 5, 1, 2 ^ 256 - 1, 1, 0], [3, 1, 2, 3]]

def h (k : Nat) : Nat := 2 ^ 250 + 1000 * k + 3

def layerCalls : List (List Nat) :=
  [[0, 0], [1, 1, 6, h 1, h 9], [1, 0, 6, h 1], [2, 0, 6, 7, h 1, h 2], [2, 2, 6, 9, h 1, h 2, h 8, h 9],
   [2, 1, 6, 9, h 1, h 2, h 8], [3, 1, 4, 5, 9, h 1, h 2, h 3, h 7], [4, 2, 2, 5, 8, 9, h 1, h 2, h 3, h 4, h 5, h 6],
   [3, 5, 1, 3, 5, h 1, h 2, h 3, h 4, h 5, h 6, h 7, h 8]]


/-! ### Each kernel has its function's outcome on every sample, and what `asksAll` takes

Every sample is run as compiled code (`#guard`). Two of each function, one
that returns and one that reverts (the sort reverts on none), are also
evaluated by Lean's kernel: that is what a generated check does, and it
costs memory by the sample. -/

#guard agree rpowKernel rpowCall rpowCalls
#guard agree verifyAKernel verifyACall verifyACalls
#guard agree sortUniqueKernel sortUniqueCall sortCalls
#guard agree layerKernel layerCall layerCalls

set_option maxRecDepth 100000 in
theorem rpow_sample : agree rpowKernel rpowCall [[2 * wad, 10, wad], [2 ^ 130, 2, wad]] = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem verifyA_sample :
    agree verifyAKernel verifyACall [[5, 0, 3, 11, 12, 13, 1, 0, 1], [5, 0, 2, P, 12, 0, 1]] = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem sort_sample : agree sortUniqueKernel sortUniqueCall [[5, 4, 1, 3, 1, 4], [2, 9, 9]] = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem layer_sample :
    agree layerKernel layerCall [[2, 2, 6, 9, h 1, h 2, h 8, h 9], [2, 1, 6, 9, h 1, h 2, h 8]] = true := by
  decide +kernel

/-- Without its questions: the requirements that are not `ran` or `ranIf`. -/
def unasked (k : Compiled) : Compiled :=
  { k with requires := k.requires.filter fun | .ran _ => false | .ranIf .. => false | _ => true }

theorem asks_four :
    (rpowKernel.asksAll && verifyAKernel.asksAll && sortUniqueKernel.asksAll && layerKernel.asksAll) = true := by
  decide +kernel

/-- A kernel whose loop can fail and that does not ask is refused; the
    sort's loops cannot fail, so it asks nothing and is taken as it is. -/
theorem asks_refused :
    ((unasked rpowKernel).asksAll || (unasked verifyAKernel).asksAll || (unasked layerKernel).asksAll) = false := by
  decide +kernel

end Meaning
