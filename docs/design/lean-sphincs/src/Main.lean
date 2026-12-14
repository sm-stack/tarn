import Adder.Prelude
open Adder.Surface
open scoped Adder.Surface.WordOps
open Adder (currentCall iterate keccakOf)

namespace Sphincs

-- Nodes are the high 18 bytes of each digest. Hash the children in
-- tree order, authenticating the level and parent index in the address.
def parent [CallCtx] (base index pos level node : Nat) : Nat :=
  let right := (index &&& (1 <<< (level - 1))) != 0
  let sibling := currentCall pos
  let addr := (level <<< 224) ||| (index <<< (192 - level))
  let leftChild := if right then sibling else node
  let rightChild := if right then node else sibling
  keccakOf currentCall [(base,0,32), (addr,0,8), (leftChild,0,18), (rightChild,0,18)]

def path10 [CallCtx] (base ix pos h0 : Nat) : Nat :=
  let h1 := parent base ix (pos + 0) 1 h0
  let h2 := parent base ix (pos + 18) 2 h1
  let h3 := parent base ix (pos + 36) 3 h2
  let h4 := parent base ix (pos + 54) 4 h3
  let h5 := parent base ix (pos + 72) 5 h4
  let h6 := parent base ix (pos + 90) 6 h5
  let h7 := parent base ix (pos + 108) 7 h6
  let h8 := parent base ix (pos + 126) 8 h7
  let h9 := parent base ix (pos + 144) 9 h8
  let h10 := parent base ix (pos + 162) 10 h9
  h10

@[plain_fn] def path5 [CallCtx] (base ix pos h0 : Nat) : Nat :=
  let h1 := parent base ix (pos + 0) 1 h0
  let h2 := parent base ix (pos + 18) 2 h1
  let h3 := parent base ix (pos + 36) 3 h2
  let h4 := parent base ix (pos + 54) 4 h3
  let h5 := parent base ix (pos + 72) 5 h4
  h5

@[plain_fn] def path18 [CallCtx] (base ix pos h0 : Nat) : Nat :=
  let h1 := parent base ix (pos + 0) 1 h0
  let h2 := parent base ix (pos + 18) 2 h1
  let h3 := parent base ix (pos + 36) 3 h2
  let h4 := parent base ix (pos + 54) 4 h3
  let h5 := parent base ix (pos + 72) 5 h4
  let h6 := parent base ix (pos + 90) 6 h5
  let h7 := parent base ix (pos + 108) 7 h6
  let h8 := parent base ix (pos + 126) 8 h7
  let h9 := parent base ix (pos + 144) 9 h8
  let h10 := parent base ix (pos + 162) 10 h9
  let h11 := parent base ix (pos + 180) 11 h10
  let h12 := parent base ix (pos + 198) 12 h11
  let h13 := parent base ix (pos + 216) 13 h12
  let h14 := parent base ix (pos + 234) 14 h13
  let h15 := parent base ix (pos + 252) 15 h14
  let h16 := parent base ix (pos + 270) 16 h15
  let h17 := parent base ix (pos + 288) 17 h16
  let h18 := parent base ix (pos + 306) 18 h17
  h18

-- FORS authenticates one secret per tree. The low ten bits select
-- the leaf, and the tree number occupies the next four bits.
def fors [CallCtx] (base index pos : Nat) : Nat :=
  let leaf := keccakOf currentCall [(base,0,32), (index <<< 192,0,8), (currentCall pos,0,18)]
  path10 base index (pos + 18) leaf

def treeIndex (digest tree : Nat) : Nat :=
  (tree <<< 10) ||| ((digest >>> (246 - 10 * tree)) &&& 1023)

@[plain_fn] def forest [CallCtx] (base digest pos : Nat) : Nat :=
  let nodes := base ||| (3 <<< 32)
  let keyAddr := base ||| (4 <<< 32)
  let f0 := fors nodes (treeIndex digest 0) (pos + 18)
  let f1 := fors nodes (treeIndex digest 1) (pos + 216)
  let f2 := fors nodes (treeIndex digest 2) (pos + 414)
  let f3 := fors nodes (treeIndex digest 3) (pos + 612)
  let f4 := fors nodes (treeIndex digest 4) (pos + 810)
  let f5 := fors nodes (treeIndex digest 5) (pos + 1008)
  let f6 := fors nodes (treeIndex digest 6) (pos + 1206)
  let f7 := fors nodes (treeIndex digest 7) (pos + 1404)
  let f8 := fors nodes (treeIndex digest 8) (pos + 1602)
  let f9 := fors nodes (treeIndex digest 9) (pos + 1800)
  let f10 := fors nodes (treeIndex digest 10) (pos + 1998)
  let f11 := fors nodes (treeIndex digest 11) (pos + 2196)
  let f12 := fors nodes (treeIndex digest 12) (pos + 2394)
  let f13 := fors nodes (treeIndex digest 13) (pos + 2592)
  let f14 := fors nodes (treeIndex digest 14) (pos + 2790)
  let f15 := fors nodes (treeIndex digest 15) (pos + 2988)
  keccakOf currentCall [(keyAddr,0,32), (0,0,8),
    (f0,0,18), (f1,0,18), (f2,0,18), (f3,0,18), (f4,0,18), (f5,0,18),
    (f6,0,18), (f7,0,18), (f8,0,18), (f9,0,18), (f10,0,18), (f11,0,18),
    (f12,0,18), (f13,0,18), (f14,0,18), (f15,0,18)]

-- WOTS+ advances each signature element from its digit through step 14.
def chain [CallCtx] (value remaining addr base : Nat) : Nat :=
  -- The remaining count is a nibble. Specialize the sixteen possible lengths.
  Adder.uptoFrom 15 0 remaining fun count =>
    iterate count value fun rem v =>
      keccakOf currentCall [(base,0,32), (addr,0,7), (15 - rem,31,1), (v,0,18)]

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

def endpoint [CallCtx] (base pos remaining i : Nat) : Nat :=
  let value := currentCall (pos + (4 + 18 * i))
  let steps := (remaining >>> (252 - 4 * i)) &&& 15
  chain value steps (i <<< 224) base

@[plain_fn] def wots [CallCtx] (base msg pos : Nat) : Nat × Nat :=
  let d := keccakOf currentCall [(base ||| (7 <<< 32),0,32), (0,0,8), (msg,0,18), (currentCall pos,0,4)]
  let sum := checksum d
  let leafAddr := base ||| (1 <<< 32)
  let remaining := Adder.wnot d
  let w0 := endpoint base pos remaining 0
  let w1 := endpoint base pos remaining 1
  let w2 := endpoint base pos remaining 2
  let w3 := endpoint base pos remaining 3
  let w4 := endpoint base pos remaining 4
  let w5 := endpoint base pos remaining 5
  let w6 := endpoint base pos remaining 6
  let w7 := endpoint base pos remaining 7
  let w8 := endpoint base pos remaining 8
  let w9 := endpoint base pos remaining 9
  let w10 := endpoint base pos remaining 10
  let w11 := endpoint base pos remaining 11
  let w12 := endpoint base pos remaining 12
  let w13 := endpoint base pos remaining 13
  let w14 := endpoint base pos remaining 14
  let w15 := endpoint base pos remaining 15
  let w16 := endpoint base pos remaining 16
  let w17 := endpoint base pos remaining 17
  let w18 := endpoint base pos remaining 18
  let w19 := endpoint base pos remaining 19
  let w20 := endpoint base pos remaining 20
  let w21 := endpoint base pos remaining 21
  let w22 := endpoint base pos remaining 22
  let w23 := endpoint base pos remaining 23
  let w24 := endpoint base pos remaining 24
  let w25 := endpoint base pos remaining 25
  let w26 := endpoint base pos remaining 26
  let w27 := endpoint base pos remaining 27
  let w28 := endpoint base pos remaining 28
  let w29 := endpoint base pos remaining 29
  let w30 := endpoint base pos remaining 30
  let w31 := endpoint base pos remaining 31
  let w32 := endpoint base pos remaining 32
  let w33 := endpoint base pos remaining 33
  let w34 := endpoint base pos remaining 34
  let w35 := endpoint base pos remaining 35
  let leaf := keccakOf currentCall [(leafAddr,0,32), (0,0,8),
    (w0,0,18), (w1,0,18), (w2,0,18), (w3,0,18), (w4,0,18), (w5,0,18),
    (w6,0,18), (w7,0,18), (w8,0,18), (w9,0,18), (w10,0,18), (w11,0,18),
    (w12,0,18), (w13,0,18), (w14,0,18), (w15,0,18), (w16,0,18), (w17,0,18),
    (w18,0,18), (w19,0,18), (w20,0,18), (w21,0,18), (w22,0,18), (w23,0,18),
    (w24,0,18), (w25,0,18), (w26,0,18), (w27,0,18), (w28,0,18), (w29,0,18),
    (w30,0,18), (w31,0,18), (w32,0,18), (w33,0,18), (w34,0,18), (w35,0,18)]
  (leaf, sum)

-- The hypertree has layers of heights 5, 5 and 18. Each layer
-- authenticates the preceding root with a 652-byte WOTS+ signature.
@[plain_fn] def accepts [CallCtx] (seed root m0 m1 pos : Nat) : Nat :=
  let d := keccakOf currentCall [(currentCall pos,0,18),(seed,0,18),(root,0,18),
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
  let size := calldataSize.val
  require! callValue == 0
  require! (wordAt 0).val >>> 224 == 0xf2fd7e98
  require! size >= 164
  require! offset.val < 2^64
  require! offset.val + 35 < size
  let len := (wordAt (offset.val + 4)).val
  require! len < 2^64
  require! offset.val + len + 36 <= size
  let valid := len == 5646 && (seed.val <<< 144) == 0 && (m1.val <<< 32) == 0
  return [if valid then Sphincs.accepts seed.val root.val m0.val m1.val (offset.val + 36) else 0]
