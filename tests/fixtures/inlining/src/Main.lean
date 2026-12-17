import Adder.Prelude
open Adder Adder.Prelude

-- Two independent lookup tables cross EIP-170 together. Each lookup
-- consumes a word, so the linker can keep either table in a satellite.
def squares : Array Nat := ((List.range 400).map fun i => 2^248 + i * i).toArray
def cubes : Array Nat := ((List.range 400).map fun i => 2^248 + i * i * i).toArray

def squareAt (x : Word) : Word :=
  let i := x &&& 255
  squares[i]! - 2^248 + 2 * i + 1

def cubeAt (x : Word) : Word :=
  let i := x &&& 255
  cubes[i]! - 2^248 + 3 * i * i + 3 * i + 1

def tablePair (cd : Call) : May (List Word) := kernel_do
  let x := cd 0
  return [squareAt x, cubeAt x]
