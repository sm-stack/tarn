import Adder.Prelude
open Adder Adder.Prelude

def live (cd : Call) : May (List Word) := kernel_do
  let mut x0 := cd 32
  let mut x1 := cd 64
  let mut x2 := cd 96
  let mut x3 := cd 128
  let mut x4 := cd 160
  let mut x5 := cd 192
  let mut x6 := cd 224
  let mut x7 := cd 256
  let mut x8 := cd 288
  let mut x9 := cd 320
  let mut x10 := cd 352
  let mut x11 := cd 384
  let mut x12 := cd 416
  let mut x13 := cd 448
  let mut x14 := cd 480
  let mut x15 := cd 512
  let mut x16 := cd 544
  let mut x17 := cd 576
  let mut x18 := cd 608
  let mut x19 := cd 640
  let mut x20 := cd 672
  for i in [0:4] do
    -- i is below 4, so breaking cannot hide the revert for 5. Check the
    -- stop first so the scalar plan can discharge the guard on exit.
    if i = cd 0 then break
    if cd 0 = 5 then throw [7]
    if x0 = 1 then
      x1 := x1 + 3
    else
      x1 := x1 + 2
    x0 := x0 + 1
    x1 := x1 + 2
    x2 := x2 + 3
    x3 := x3 + 4
    x4 := x4 + 5
    x5 := x5 + 6
    x6 := x6 + 7
    x7 := x7 + 8
    x8 := x8 + 9
    x9 := x9 + 10
    x10 := x10 + 11
    x11 := x11 + 12
    x12 := x12 + 13
    x13 := x13 + 14
    x14 := x14 + 15
    x15 := x15 + 16
    x16 := x16 + 17
    x17 := x17 + 18
    x18 := x18 + 19
    x19 := x19 + 20
    x20 := x20 + 21
  return [x0 + x1 + x2 + x3 + x4 + x5 + x6 + x7 + x8 + x9 + x10 + x11 + x12 + x13 + x14 + x15 + x16 + x17 + x18 + x19 + x20]
