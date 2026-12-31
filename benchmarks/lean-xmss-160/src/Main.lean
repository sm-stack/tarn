import Tarn
open Tarn hiding dispatch
open Tarn.Tx

-- Pair adjacent digits and nibbles. The largest prefix sum is 240.
def digitSum (digestWord : Nat) : Nat :=
  let d := wshr 96 digestWord
  let pairs := 0x3333333333333333333333333333333333333333
  let nibbles := 0x0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
  let x := wadd (wand d pairs) (wand (wshr 2 d) pairs)
  let y := wadd (wand x nibbles) (wand (wshr 4 x) nibbles)
  wand (wshr 152 (wmul y 0x0101010101010101010101010101010101010101)) 255

-- Each complemented base-4 digit gives the remaining chain length.
def endpoint (seed addr counts i : Nat) : Tx Nat := do
  let start ← Core.callWord (wadd 348 (wmul 20 i))
  let steps := wand (wshr (wsub 254 (wmul 2 i)) counts) 3
  let mut h : Bytes32 := Word256.ofNat start
  for j in [0:steps] do
    let step := wadd (wsub 3 steps) j
    h := Word256.ofNat (← Core.hashPacked [(seed,0,20), (addr,0,14), (wshl 224 i,0,7), (step,31,1), (h.val,0,20)])
  return h.val

-- The prefix and all 80 chain endpoints form one 1,642-byte preimage.
def leaf (seed addr counts : Nat) : Tx Nat := do
  let mut buf := bytesOf 20 (wshr 96 seed) ++ bytesOf 14 (wshr 144 (wor (wshl 176 1) addr)) ++ bytesOf 8 0
  for i in [0:80] do
    let x ← endpoint seed addr counts i
    buf := buf ++ bytesOf 20 (wshr 96 x)
  hashBytes buf

def climb (seed e start : Nat) : Tx Nat := do
  let mut h : Bytes32 := Word256.ofNat start
  for i in [0:32] do
    let sibling ← Core.callWord (wadd 1948 (wmul 20 i))
    let right := wand e (wshl i 1)
    let level := wadd i 1
    let tree := wor (wshl 224 level) (wshl (wsub 192 level) e)
    h := Word256.ofNat (← Core.hashPacked [(seed,0,20), (wshl 176 2,0,14), (tree,0,8),
      (if right = 0 then h.val else sibling,0,20), (if right = 0 then sibling else h.val,0,20)])
  return h.val

-- Domain separator for leanXMSS:160-v1.
def frame : Nat := 0x00126c65616e584d53533a3136302d7631000000000000000000000000000000

-- Upstream accepts only the canonical offsets, lengths and zero padding.
def verify (pk msg sig : CallBytes) : Tx Bool := do
  Core.req (decide ((← Core.callSize) = 2596)) []
  Core.req (decide (pk.off = 132) && decide (msg.off = 228) && decide (sig.off = 324)) []
  Core.req (decide (pk.len = 40) && decide (msg.len = 40) && decide (sig.len = 2264)) []
  Core.req (decide (wshr 64 (← Core.callWord 172) = 0) && decide (wshr 64 (← Core.callWord 268) = 0) &&
    decide (wshr 192 (← Core.callWord 2588) = 0)) []
  let seed ← Core.callWord 132
  let root ← Core.callWord 152
  let index ← Core.callWord 324
  let d ← Core.hashPacked [((← Core.callWord 328),0,20), (seed,0,20), (root,0,20), (frame,0,20),
    ((← Core.callWord 228),0,32), ((← Core.callWord 260),0,8), (index,0,4)]
  if digitSum d != 160 then return false
  let e := wshr 224 index
  let top ← climb seed e (← leaf seed (wshl 144 e) (wnot d))
  return wshr 96 top == wshr 96 root

contract dispatch [verify]
