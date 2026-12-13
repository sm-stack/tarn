import Adder.Prelude
open Adder Adder.Prelude
set_option maxHeartbeats 650000
set_option maxRecDepth 32000
set_option adder.kernelSeconds 15

-- Header is batch selector and root. Each record contains index, raw
-- little-endian leaf bytes, then leaf-to-root full-width siblings.
@[plain_fn] def climb (cd : Call) (start depth index node : Word) : May Word := do
  let mut h := node
  for i in [0:((depth >>> 2) &&& 7)] do
    let pos := start + 128*i
    let bits := index >>> (4*i)
    let s0 := cd (pos+0)
    let x0 := (h ^^^ s0) * ((bits >>> 0) &&& 1)
    h := keccak cd [h ^^^ x0,s0 ^^^ x0]
    let s1 := cd (pos+32)
    let x1 := (h ^^^ s1) * ((bits >>> 1) &&& 1)
    h := keccak cd [h ^^^ x1,s1 ^^^ x1]
    let s2 := cd (pos+64)
    let x2 := (h ^^^ s2) * ((bits >>> 2) &&& 1)
    h := keccak cd [h ^^^ x2,s2 ^^^ x2]
    let s3 := cd (pos+96)
    let x3 := (h ^^^ s3) * ((bits >>> 3) &&& 1)
    h := keccak cd [h ^^^ x3,s3 ^^^ x3]
  for j in [0:(depth &&& 3)] do
    let i := (depth &&& 28)+j
    let sibling := cd (start + 32*i)
    let swap := (h ^^^ sibling) * ((index >>> i) &&& 1)
    h := keccak cd [h ^^^ swap,sibling ^^^ swap]
  return h

def verifyPaths (cd : Call) : May (List Nat) := do
  let k := cd 0
  require! wlt k 6
  let widths : Array Nat := #[24,32,128,256,256,256]
  let counts : Array Nat := #[45,45,29,21,17,14]
  let heights : Array Nat := #[24,24,23,21,19,17]
  let width := widths[k]! &&& 511
  let depth := heights[k]!
  let count := counts[k]! &&& 63
  let stride := 32+width+32*depth
  require! weq (dataSize cd) (64+count*stride)
  let mut valid := 1
  for i in [0:count] do
    let pos := 64 + stride*i
    let index := cd pos
    let leaf := keccakBytes cd (dataBytes cd (32+pos) width)
    let root ← climb cd (32+pos+width) depth index leaf
    valid := valid &&& wiszero (index >>> depth) &&& weq (cd 32) root
  require! valid
  return [1]
