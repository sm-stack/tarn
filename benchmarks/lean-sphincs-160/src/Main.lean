import Params
open Tarn hiding dispatch
open Tarn.Tx
open S160

def climbPath (seed addr levels idx pos start : Nat) : Tx Nat := do
  let mut h : Bytes32 := Word256.ofNat start
  for i in [0:levels] do
    let sibling ← Core.callWord (wadd pos (wmul n i))
    let right := wand idx (wshl i 1)
    let level := wadd i 1
    let tree := wor (wshl 224 level) (wshl (wsub 192 level) idx)
    h := Word256.ofNat (← Core.hashPacked [(seed,0,20), (addr,0,14), (tree,0,8),
      (if right = 0 then h.val else sibling,0,20), (if right = 0 then sibling else h.val,0,20)])
  return h.val

-- Seed, compressed address and eight zero bytes before the nodes.
def header (seed addr tag : Nat) :=
  bytesOf 20 (wshr 96 seed) ++ bytesOf 14 (wshr 144 (wor addr (wshl 176 tag))) ++ bytesOf 8 0

def forest (seed base d pos : Nat) : Tx Nat := do
  let addr := wor base (wshl 176 3)
  let mut buf := header seed base 4
  for i in [0:trees] do
    let idx := wor (wshl 10 i) (wand (wshr (wsub 246 (wmul 10 i)) d) 1023)
    let atLeaf := wadd pos (wadd n (wmul opening i))
    let leaf ← Core.hashPacked [(seed,0,20), (addr,0,14), (wshl 192 idx,0,8), ((← Core.callWord atLeaf),0,20)]
    let root ← climbPath seed addr height idx (wadd atLeaf n) leaf
    buf := buf ++ bytesOf 20 (wshr 96 root)
  hashBytes buf

-- Sum adjacent nibbles, adjacent bytes and then the ten 16-bit lanes.
def checksum (digits : Nat) : Nat :=
  let d := wshr 96 digits
  let b := wadd (wand d nibbleMask) (wand (wshr 4 d) nibbleMask)
  let c := wadd (wand b byteMask) (wand (wshr 8 b) byteMask)
  wand (wshr 144 (wmul c laneSum)) 65535

-- A complemented digit gives the number of remaining chain steps.
def endpoint (seed addr counts pos i : Nat) : Tx Nat := do
  let start ← Core.callWord (wadd pos (wadd 4 (wmul n i)))
  let steps := wand (wshr (wsub 252 (wmul 4 i)) counts) 15
  let mut h : Bytes32 := Word256.ofNat start
  for j in [0:steps] do
    let step := wadd (wsub 15 steps) j
    h := Word256.ofNat (← Core.hashPacked [(seed,0,20), (wor addr (wshl 112 i),0,21), (step,31,1), (h.val,0,20)])
  return h.val

def wotsLeaf (seed addr d pos : Nat) : Tx Nat := do
  let mut buf := header seed addr 1
  for i in [0:chains] do
    let h ← endpoint seed addr (wnot d) pos i
    buf := buf ++ bytesOf 20 (wshr 96 h)
  hashBytes buf

def layer (seed base levels idx msg pos : Nat) : Tx (Nat × Nat) := do
  let addr := wor base (wshl 144 idx)
  let d ← Core.hashPacked [(seed,0,20), (wor addr (wshl 176 7),0,14), (0,0,8), (msg,0,20), ((← Core.callWord pos),0,4)]
  let leaf ← wotsLeaf seed addr d pos
  let root ← climbPath seed (wor base (wshl 176 2)) levels idx (wadd pos wotsBytes) leaf
  return (root, checksum d)

-- Solidity accepts an unaligned signature offset and no final padding.
-- Check the space left before adding an offset or reading the length.
def verify : Tx Bool := do
  let size ← Core.callSize
  Core.req (decide (164 ≤ size)) []
  let offset ← Core.callWord 132
  Core.req (decide (offset ≤ wsub size 36)) []
  let len ← Core.callWord (wadd 4 offset)
  let pos := wadd 36 offset
  Core.req (decide (len ≤ wsub size pos)) []
  let seed ← Core.callWord 4
  let root ← Core.callWord 36
  let m0 ← Core.callWord 68
  let m1 ← Core.callWord 100
  if len != sigBytes || wshl 160 seed != 0 || wshl 64 m1 != 0 then return false
  let d ← Core.hashPacked [((← Core.callWord pos),0,20), (seed,0,20), (root,0,20), (frame,0,20), (m0,0,32), (m1,0,8)]
  let tree := wand (wshr 48 d) 0x1ffffff
  let idx := wand (wshr 40 d) 31
  let bottom := wshl 184 tree
  let msg ← forest seed (wor bottom (wshl 144 idx)) d pos
  let (r0,s0) ← layer seed bottom 5 idx msg (wadd pos firstWots)
  let topIndex := wshr 5 tree
  let middle := wor (wshl 248 1) (wshl 184 topIndex)
  let (r1,s1) ← layer seed middle 5 (wand tree 31) r0 (wadd pos secondWots)
  let (r2,s2) ← layer seed (wshl 248 2) 20 topIndex r1 (wadd pos thirdWots)
  return s0 == target && s1 == target && s2 == target && wshl 96 (wshr 96 r2) == root

contract dispatch [raw verify "verify(bytes32,bytes32,bytes32,bytes32,bytes)(bool)"]
