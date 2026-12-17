import Params
set_option adder.coreOnly true

-- FIPS 202, iota, least significant bit first.
open Adder.Surface in
table! roundConstants : Array Nat := #[
    1, 0x8082, 0x800000000000808a, 0x8000000080008000,
    0x808b, 0x80000001, 0x8000000080008081, 0x8000000000008009,
    0x8a, 0x88, 0x80008009, 0x8000000a,
    0x8000808b, 0x800000000000008b, 0x8000000000008089, 0x8000000000008003,
    0x8000000000008002, 0x8000000000000080, 0x800a, 0x800000008000000a,
    0x8000000080008081, 0x8000000000008080, 0x80000001, 0x8000000080008008]

-- Parents at each radix-4 stage are 1, 4…7, 16…31 and 64…127.
-- Each 55-bit field packs a root and its 32-bit Shoup reciprocal.
open Adder.Surface in
table! roots : Array Nat := Id.run do
  let field := fun (j : Nat) =>
    let exponent := (List.range 8).foldl (fun acc k => 2*acc + ((j >>> k) &&& 1)) 0
    let w := 1753^exponent % Q
    w + ((w * 2^32 / Q) <<< 23)
  let mut out := #[]
  for stage in [0:4] do
    let width := 4^stage
    for i in [width:2*width] do
      out := out.push (field i + (field (2*i) <<< 55) + (field (2*i+1) <<< 110))
  return out
