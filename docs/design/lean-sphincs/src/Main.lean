import Adder.Prelude
open Adder.Surface
open scoped Adder.Surface.WordOps

namespace Sphincs

-- Nodes are the high 18 bytes of each digest. Hash the children in
-- tree order, authenticating the level and parent index in the address.
def parent [CallCtx] (base index pos level node : Nat) : Nat :=
  let right := (index &&& (1 <<< (level - 1))) != 0
  let sibling := loadWord pos
  let addr := (level <<< 224) ||| (index <<< (192 - level))
  let leftChild := if right then sibling else node
  let rightChild := if right then node else sibling
  keccakPacked [(base,0,32), (addr,0,8), (leftChild,0,18), (rightChild,0,18)]

def path [CallCtx] (height base ix pos leaf : Nat) : Nat := Id.run do
  let mut node := leaf
  for i in [0:height] do
    node := parent base ix (pos + 18*i) (i+1) node
  return node

@[plain_fn] def path5 [CallCtx] (base ix pos leaf : Nat) := path 5 base ix pos leaf
@[plain_fn] def path18 [CallCtx] (base ix pos leaf : Nat) := path 18 base ix pos leaf

-- FORS authenticates one secret per tree. The low ten bits select
-- the leaf, and the tree number occupies the next four bits.
def fors [CallCtx] (base index pos : Nat) : Nat :=
  let leaf := keccakPacked [(base,0,32), (index <<< 192,0,8), (loadWord pos,0,18)]
  path 10 base index (pos + 18) leaf

def treeIndex (digest tree : Nat) : Nat :=
  (tree <<< 10) ||| ((digest >>> (246 - 10 * tree)) &&& 1023)

@[plain_fn] def forest [CallCtx] (base digest pos : Nat) : Nat :=
  let nodes := base ||| (3 <<< 32)
  let keyAddr := base ||| (4 <<< 32)
  let roots := Id.run do
    let mut a : Array Nat := #[]
    for i in [0:16] do
      a := a.push (fors nodes (treeIndex digest i) (pos + (18 + 198*i)))
    return a
  keccakPrefixArray [(keyAddr,0,32), (0,0,8)] roots 0 18

-- Sum the 36 nibbles in parallel. Pair adjacent digits, then bytes,
-- then use a horizontal sum across nine 16-bit lanes.
def checksum (digits : Nat) : Nat :=
  let d := digits >>> 112
  let m := 0x0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
  let b := (d &&& m) + ((d >>> 4) &&& m)
  let u := 0x00ff00ff00ff00ff00ff00ff00ff00ff00ff
  let c := (b &&& u) + ((b >>> 8) &&& u)
  let total := (c * 0x000100010001000100010001000100010001) >>> 128
  total &&& 65535

-- Advance each WOTS+ element from its digit through step 14.
def endpoint [CallCtx] (base pos digits i : Nat) : Nat := Id.run do
  let mut value := loadWord (pos + (4 + 18*i))
  let digit := (digits >>> (252 - 4*i)) &&& 15
  let addr := i <<< 224
  for step in [digit:15] do
    value := keccakPacked [(base,0,32), (addr,0,7), (step,31,1), (value,0,18)]
  return value

@[plain_fn] def wots [CallCtx] (base msg pos : Nat) : Nat × Nat :=
  let d := keccakPacked [(base ||| (7 <<< 32),0,32), (0,0,8), (msg,0,18), (loadWord pos,0,4)]
  let sum := checksum d
  let leafAddr := base ||| (1 <<< 32)
  let ends := Id.run do
    let mut a : Array Nat := #[]
    for i in [0:36] do
      a := a.push (endpoint base pos d i)
    return a
  let leaf := keccakPrefixArray [(leafAddr,0,32), (0,0,8)] ends 0 18
  (leaf, sum)

-- The hypertree has layers of heights 5, 5 and 18. Each layer
-- authenticates the preceding root with a 652-byte WOTS+ signature.
@[plain_fn] def accepts [CallCtx] (seed root m0 m1 pos : Nat) : Nat :=
  let d := keccakPacked [(loadWord pos,0,18),(seed,0,18),(root,0,18),
    (0x00286c65616e5350484900000000000000000000000000000000000000000000,0,10),(0x4e43533a6e31383a68352e352e31383a6b313661313077313676333654333430,0,32),(m0,0,32),(m1,0,4)]
  let tree := (d >>> 72) &&& 0x7fffff
  let index := (d >>> 64) &&& 31
  let bottom := seed ||| (tree <<< 40)
  let message := forest (bottom ||| index) d pos
  let (first, firstSum) := wots (bottom ||| index) message (pos + 3186)
  let h := path5 (bottom ||| (2 <<< 32)) index (pos + 3838) first
  let middleIndex := tree &&& 31
  let topIndex := tree >>> 5
  let middle := seed ||| (1 <<< 104) ||| (topIndex <<< 40)
  let (second, secondSum) := wots (middle ||| middleIndex) h (pos + 3928)
  let g := path5 (middle ||| (2 <<< 32)) middleIndex (pos + 4580) second
  let top := seed ||| (2 <<< 104)
  let (third, thirdSum) := wots (top ||| topIndex) g (pos + 4670)
  let z := path18 (top ||| (2 <<< 32)) topIndex (pos + 5322) third
  (firstSum == 340 && secondSum == 340 && thirdSum == 340 && (z >>> 112 <<< 112) == root).toNat

end Sphincs

-- Preserve the reference decoder's bounds and padding checks.
def verify [CallCtx] (seed root m0 m1 : Bytes32) (offset : U256) : May (List Nat) := do
  let size := calldataLength
  require! callValue == 0
  require! loadWord 0 >>> 224 == 0xf2fd7e98
  require! size >= 164
  require! offset.val < 2^64
  require! offset.val + 35 < size
  let len := loadWord (offset.val + 4)
  require! len < 2^64
  require! offset.val + len + 36 <= size
  let valid := len == 5646 && (seed.val <<< 144) == 0 && (m1.val <<< 32) == 0
  return [if valid then Sphincs.accepts seed.val root.val m0.val m1.val (offset.val + 36) else 0]
