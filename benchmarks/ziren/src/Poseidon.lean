import Params
set_option adder.coreOnly true

open Adder.Surface Adder.Surface.View Ziren
open scoped Adder.Surface.WordOps
open Adder (wmod wand)
set_option maxRecDepth 16000

namespace KB

@[adder_pure] abbrev prime : Nat := 2130706433
@[adder_pure] def lane (x i : Nat) := wand (x >>> (64 * i)) 0xffffffffffffffff
@[adder_pure] def row (a b c d : Nat) := a + (b <<< 64) + (c <<< 128) + (d <<< 192)
@[adder_pure] def sum4 (x : Nat) := (x * 0x1000000000000000100000000000000010000000000000001) >>> 192
@[adder_pure] def cube (x : Nat) := wmod (x * x * x) prime

-- Four independent 64-bit lanes. The input to M4 has each lane below p.
-- After the cross-row sum every lane is below 35p, so the next cube fits.
-- Cyclic convolution in base 2^64. The modulus wraps the high product
-- into the low lanes, and all four sums are below 7p.
@[adder_pure] def m4 (x : Nat) :=
  mulmod x 0x3000000000000000100000000000000010000000000000002
    0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff

@[adder_pure] def mix (a b c d : Nat) :=
  let x := m4 a
  let y := m4 b
  let z := m4 c
  let w := m4 d
  let s := x + y + z + w
  (x + s, y + s, z + s, w + s)

@[adder_pure] def sbox (x k : Nat) :=
  let y := x + k
  row (cube (lane y 0)) (cube (lane y 1)) (cube (lane y 2)) (cube (lane y 3))

-- Ziren RC_16_30, external rounds 0..3 and 24..27 packed by row.
def outer : Array Nat := #[
  0x0000000023e63782000000000392dc75000000006d548efc000000007dc44305,
  0x000000005fc4560900000000664898b9000000004be360ff00000000263157ef,
  0x000000002a89b83500000000594e61520000000057619f0300000000611b1d07,
  0x000000006af37c2d0000000075f8c79500000000756a60ff0000000036585060,
  0x0000000043761839000000003dcebd25000000002d3f4a46000000005df22fef,
  0x000000007861d4bd000000003542fef10000000074319b3c00000000406b02dc,
  0x00000000323e1dc800000000445c842300000000229bded7000000003b7ab78b,
  0x0000000004e090d20000000056200eab0000000058162cd90000000020b73dec,
  0x000000000afe68610000000055d50d1d000000005d37bc660000000001a64335,
  0x0000000045eccd58000000005dedfd2200000000533f25f2000000001be445df,
  0x00000000797669630000000025c5205b000000002d9920e400000000082c5e5c,
  0x000000006a4c434f000000002046e05f0000000070fe8a27000000001a62d003,
  0x000000000ea49b8f000000005bea6ca50000000035f1c46d000000001e7787e3,
  0x0000000074fd7aea00000000110f53bf000000000c0451e90000000078ba12d0,
  0x000000004a29c2b80000000025a0cda700000000389fbfdd00000000172d9ed5,
  0x000000001a50b87800000000045a0296000000003eb4c55e00000000241f68b7,
  0x000000003dc012cb00000000346e672a0000000027e8242a000000000da7b7b4,
  0x00000000582d8f190000000027dc7e90000000003cb52e12000000004820d3e8,
  0x000000004d925f9f000000002290a271000000001565cfbe000000005b8dd597,
  0x000000001b62c5090000000072e4ce6c000000000be02f19000000005918fb20,
  0x00000000048104640000000012ac32cc000000005e3813970000000064a4ef32,
  0x000000007812d62a00000000303eba0a000000001daf625c0000000026b490f4,
  0x0000000054ee755500000000417d1de90000000026ad71d40000000055eca2f8,
  0x000000006b8e2d07000000005a55b431000000004218cf42000000000595e482,
  0x0000000006064a82000000001fe529ce00000000530d630a0000000030e0eafb,
  0x0000000078f81f5c0000000072089277000000007275b04b000000002813a8b2,
  0x000000003babda8400000000761d08480000000016e8420c000000001db7810b,
  0x000000001ac7111e0000000069a432e1000000000561bb09000000000cf0dcd4,
  0x0000000005b366a90000000037fdbce5000000000d76289300000000544b5a38,
  0x000000006f1861650000000024b520170000000046762dbc000000004df47209,
  0x000000005856ef92000000002e08a886000000004f59931a000000002fe5b139,
  0x0000000005050d3f000000005b383b200000000067cf3f6b0000000069a2a252]
def inner : Array Nat := #[1196780786, 36046858, 1374600958, 1747514347, 766236642, 1648402910, 1418914503, 1286942262, 859661334, 1548195514, 104929687, 61203351, 1502431934, 130182653, 1175952680, 1564209905, 1165280628, 1170945922, 792169465, 2066954820]
def full (a b c d start : Nat) : View (Nat × Nat × Nat × Nat) := adder_do
  unchecked do
    let mut x := a
    let mut y := b
    let mut z := c
    let mut w := d
    for i in [0:4] do
      let k := start + 4 * i
      let (a', b', c', d') := (mix (sbox x outer[k]) (sbox y outer[k+1])
        (sbox z outer[k+2]) (sbox w outer[k+3]))
      x := a'
      y := b'
      z := c'
      w := d'
    return (x,y,z,w)

@[adder_pure] def dot (x k s i : Nat) := wmod (lane x i * lane k i + s) prime
@[plain_fn] def diagonal (x k s : Nat) :=
  row (dot x k s 0) (dot x k s 1) (dot x k s 2) (dot x k s 3)

@[adder_pure] def scale0 (x s : Nat) :=
  row (wmod (lane x 0 * 2130706431 + s) prime) (wmod (lane x 1 * 1 + s) prime) (wmod (lane x 2 * 2 + s) prime) (wmod (lane x 3 * 1065353217 + s) prime)
@[adder_pure] def scale1 (x s : Nat) :=
  row (wmod (lane x 0 * 3 + s) prime) (wmod (lane x 1 * 4 + s) prime) (wmod (lane x 2 * 1065353216 + s) prime) (wmod (lane x 3 * 2130706430 + s) prime)
@[adder_pure] def scale2 (x s : Nat) :=
  row (wmod (lane x 0 * 2130706429 + s) prime) (wmod (lane x 1 * 2122383361 + s) prime) (wmod (lane x 2 * 1864368129 + s) prime) (wmod (lane x 3 * 2130706306 + s) prime)
@[adder_pure] def scale3 (x s : Nat) :=
  row (wmod (lane x 0 * 8323072 + s) prime) (wmod (lane x 1 * 266338304 + s) prime) (wmod (lane x 2 * 133169152 + s) prime) (wmod (lane x 3 * 127 + s) prime)

def permute (a b c d : Nat) : View (Nat × Nat × Nat × Nat) := adder_do
  unchecked do
    let (u,v,t,r) := mix a b c d
    let (x0,y0,z0,w0) ← full u v t r 0
    let mut x := x0
    let mut y := y0
    let mut z := z0
    let mut w := w0
    for i in [0:20] do
      let first := cube (lane x 0 + inner[i])
      let x' := x - lane x 0 + first
      let s := sum4 (x' + y + z + w)
      x := scale0 x' s
      y := scale1 y s
      z := scale2 z s
      w := scale3 w s
    let (x1,y1,z1,w1) ← full x y z w 16
    let ones := row 1 1 1 1
    return (diagonal x1 ones 0, diagonal y1 ones 0, diagonal z1 ones 0, diagonal w1 ones 0)

end KB
