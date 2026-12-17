import Adder.Surface.Read

namespace Arr
open Adder

/-- Two fresh buffers of nonincreasing run-time lengths, including zero. -/
def shrink (cd : Call) (x : Nat) : May (List Nat) := kernel_do
  let mut a := (Array.replicate 4 0).set! 0 x
  for i in [0:2] do
    let b := Array.replicate (wand x (wsub 3 i)) 0
    a := b.set! 0 (wadd a[0]! (cd 36))
  return [keccakBytes cd (arrBytes a 0 a.size 32)]

/-- Both versions are observable, including writes beyond the end.
    Select an independent array of a different length at run time. -/
def pickVersion (a b : Array Nat) (flag : Nat) : May (Array Nat × Nat) := kernel_do
  if flag = 0 then return (a,0)
  return (b,1)

def snapshot (_cd : Call) (x y i flag : Nat) : May (List Nat) := kernel_do
  let a := (Array.replicate 3 0).set! 1 x
  let b := a.set! i y
  let other := (Array.replicate 2 0).set! 0 y
  let (picked,_) ← pickVersion b other flag
  return [picked[i]!, picked.size, a[i]!, b[1]!]

plain_kernel shrink
plain_kernel snapshot

def bump (a : Array Nat) : Array Nat := Id.run kernel_do
  let mut b := a
  for j in [0:b.size] do
    b := b.set! j (wadd b[j]! 1)
  return b

/-- Keep a computed array and its changed version alive together. -/
def forkBuffer (cd : Call) (x y i : Nat) : May (List Nat) := kernel_do
  let mut a := Array.replicate (wand x 31) 0
  for j in [0:a.size] do
    a := a.set! j (wadd x j)
  let b := (bump a).set! i y
  return [keccakBytes cd (arrBytes a 0 a.size 32), keccakBytes cd (arrBytes b 0 b.size 32)]

plain_kernel forkBuffer
end Arr
