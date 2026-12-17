import Params
set_option adder.coreOnly true
open Adder.Surface Adder.Surface.View Ziren
open scoped Adder.Surface.WordOps
set_option maxRecDepth 32000

-- The caller hashes the raw leaf. Each bit of the query index orders
-- the next pair, reading full-width siblings from leaf to root.
def climb (start depth index node : Nat) : View Nat := adder_do
  let cd ← context
  let mut h := node
  for i in [0:(depth >>> 2)] do
    let pos := start + 128*i
    let bits := index >>> (4*i)
    let s0 ← View.loadWord (pos+0)
    let x0 := (h ^^^ s0) * ((bits >>> 0) &&& 1)
    h := Adder.keccak cd [h ^^^ x0,s0 ^^^ x0]
    let s1 ← View.loadWord (pos+32)
    let x1 := (h ^^^ s1) * ((bits >>> 1) &&& 1)
    h := Adder.keccak cd [h ^^^ x1,s1 ^^^ x1]
    let s2 ← View.loadWord (pos+64)
    let x2 := (h ^^^ s2) * ((bits >>> 2) &&& 1)
    h := Adder.keccak cd [h ^^^ x2,s2 ^^^ x2]
    let s3 ← View.loadWord (pos+96)
    let x3 := (h ^^^ s3) * ((bits >>> 3) &&& 1)
    h := Adder.keccak cd [h ^^^ x3,s3 ^^^ x3]
  for j in [0:(depth &&& 3)] do
    let i := (depth &&& 28)+j
    let sibling ← View.loadWord (start + 32*i)
    let swap := (h ^^^ sibling) * ((index >>> i) &&& 1)
    h := Adder.keccak cd [h ^^^ swap,sibling ^^^ swap]
  return h
