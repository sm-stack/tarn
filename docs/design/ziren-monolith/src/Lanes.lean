import Extension
open Adder Adder.Prelude E4

namespace Lanes
def spread (x : Word) :=
  let v := ((x &&& 0xffffffffffffffff0000000000000000) <<< 64) ||| (x &&& 0xffffffffffffffff)
  ((v &&& 0xffffffff000000000000000000000000ffffffff00000000) <<< 32) |||
    (v &&& 0xffffffff000000000000000000000000ffffffff)

def lane (x i : Word) := wmod ((x >>> (64*i)) &&& 0xffffffffffffffff) prime
def pack (x : Word) :=
  lane x 0 + (lane x 1 <<< 32) + (lane x 2 <<< 64) + (lane x 3 <<< 96)

@[plain_fn] def normalize (x : Word) :=
  lane x 0 + (lane x 1 <<< 64) + (lane x 2 <<< 128) + (lane x 3 <<< 192)

@[plain_fn] def compact (x : Word) := pack x

@[plain_fn] def cube (x k : Word) :=
  let t := Fold.plus x k
  Fold.mul t (Fold.mul t t)
end Lanes
