import Adder.Prelude
open Adder Adder.Prelude

@[plain_fn] def large (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 : Word) : Word :=
  a0 + a1 + a2 + a3 + a4 + a5 + a6 + a7 + a8 + a9 + a10 + a11 + a12 + a13 + a14 + a15 + a16 + a17 + a18 + a19 + a20 + a21 + a22 + a23

@[plain_fn] def twice (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 : Word) : Word :=
  large a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 + large a23 a22 a21 a20 a19 a18 a17 a16 a15 a14 a13 a12 a11 a10 a9 a8 a7 a6 a5 a4 a3 a2 a1 a0

def heapstress (cd : Call) : May (List Word) := kernel_do
  let mut a := zeros 3
  a[1] := cd 32
  let x := twice (cd 0) (cd 32) (cd 64) (cd 96) (cd 128) (cd 160) (cd 192) (cd 224) (cd 256) (cd 288) (cd 320) (cd 352) (cd 384) (cd 416) (cd 448) (cd 480) (cd 512) (cd 544) (cd 576) (cd 608) (cd 640) (cd 672) (cd 704) (cd 736)
  let y := twice (cd 736) (cd 704) (cd 672) (cd 640) (cd 608) (cd 576) (cd 544) (cd 512) (cd 480) (cd 448) (cd 416) (cd 384) (cd 352) (cd 320) (cd 288) (cd 256) (cd 224) (cd 192) (cd 160) (cd 128) (cd 96) (cd 64) (cd 32) (cd 0)
  if cd 0 = 0 then return [x,y,a[1]!]
  return [x + 1, y + 2,a[1]!]
