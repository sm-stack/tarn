import Extension
open Adder Adder.Prelude E4
set_option maxHeartbeats 1000000
set_option maxRecDepth 32000
set_option adder.kernelSeconds 20

namespace LogUp

@[plain_fn] def line (x y t : Word) := plus x (mul t (minus y x))

-- The constant table selects live register indices in each plane.
-- Eight scalar products with each of two dimension-three bases
-- evaluate the lower six-dimensional subcube.
@[plain_fn] def row (cd : Call) (indices : Word) : May Nat := do
  let mut acc := 0
  for j in [0:((8+(dataSize cd &&& 15)) &&& 15)] do
    let slot := (indices >>> (8*j)) &&& 255
    acc := plus acc (mul (cd (32*slot)) (cd (4944+32*j)))
  return acc

@[plain_fn] def finish (cd : Call) (plane lo : Word) :=
  let a := choose plane (cd 1536) (cd 1440)
  let b := choose plane (cd 32) (cd 1440)
  let u := mul (minus a plane) (cd 4944)
  let v := mul (minus b plane) (cd 4976)
  let hi := plus plane (mul (plus u v) (cd 5200))
  weq (line lo hi (E4.read cd 4896)) (cd (288+32*plane))

end LogUp

open LogUp

-- The upper half has two exceptional values and 62 identical leaves.
def verifyEndpoints (cd : Call) : May (List Nat) := do
  require! weq (dataSize cd) 5456
  let plane := cd 4912
  require! wlt plane 2
  let rows : Array Nat := #[0x40403d3d3b393735,
    0x5452504e46464343,
    0x5f5f5c5c59595656,
    0x808080869666462,
    0x808080808080808,
    0x7c7a787608080808,
    0x8c8a88868482807e,
    0x2d2a27249492908e,
    0x42413f3e3c3a3805,
    0x5553514f25474544,
    0x22605e5d5b5a5857,
    0x652e2b2903682663,
    0x71706f6e6d6c6b6a,
    0x7d7b797775747372,
    0x8d8b89878583817f,
    0x2f2c28210793918f]
  let mut lo := 0
  for i in [0:8] do
    let v ← row cd rows[8*plane+i]!
    lo := plus lo (mul (cd (5200+32*i)) v)
  return [finish cd plane lo]
