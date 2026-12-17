import Extension
set_option adder.coreOnly true
open Adder.Surface Adder.Surface.View Ziren
open scoped Adder.Surface.WordOps
open Adder (wmod)
open E4

namespace Lanes
@[adder_pure] def spread (x : Nat) :=
  let v := ((x &&& 0xffffffffffffffff0000000000000000) <<< 64) ||| (x &&& 0xffffffffffffffff)
  ((v &&& 0xffffffff000000000000000000000000ffffffff00000000) <<< 32) |||
    (v &&& 0xffffffff000000000000000000000000ffffffff)

@[adder_pure] def lane (x i : Nat) := wmod ((x >>> (64*i)) &&& 0xffffffffffffffff) prime
@[adder_pure] def pack (x : Nat) :=
  lane x 0 + (lane x 1 <<< 32) + (lane x 2 <<< 64) + (lane x 3 <<< 96)

@[adder_pure] def normalize (x : Nat) :=
  lane x 0 + (lane x 1 <<< 64) + (lane x 2 <<< 128) + (lane x 3 <<< 192)


@[plain_fn] def cube (x k : Nat) :=
  let t := E4.add x k
  Fold.mul t (Fold.mul t t)
end Lanes
