import Tarn.Prelude
open Tarn Tarn.Prelude

-- Two lookup tables cross EIP-170 together, so the linker moves a sum to a
-- satellite. Its counted loop calls a leaf that takes a word and leaves one,
-- and nothing in the project hashes calldata.
def squares : Array Nat := ((List.range 400).map fun i => 2^248 + i * i).toArray
def cubes : Array Nat := ((List.range 400).map fun i => 2^248 + i * i * i).toArray

@[internal] def squareAt (x : Word) : Word :=
  let i := x &&& 255
  squares[i]! - 2^248 + 2 * i + 1

@[internal] def cubeAt (x : Word) : Word :=
  let i := x &&& 255
  cubes[i]! - 2^248 + 3 * i * i + 3 * i + 1

@[internal] def squareSum (x : Word) : Word := Id.run <| kernel_do
  let mut s := 0
  for i in [0:4] do
    s := s + squareAt (x + i)
  return s

@[internal] def cubeSum (x : Word) : Word := Id.run <| kernel_do
  let mut s := 0
  for i in [0:4] do
    s := s + cubeAt (x + i)
  return s

def tableSums (cd : Call) : May (List Word) := kernel_do
  let x := cd 0
  return [squareSum x, cubeSum x]
