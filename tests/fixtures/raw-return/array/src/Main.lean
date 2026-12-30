/- An entry with an array that returns two whole words as raw bytes. -/
import Tarn.Prelude
open Tarn.Surface

/-- Eight words of calldata, read backwards into two sums. -/
def reversed : Pure (RawReturn 64) := tarn_do
  unchecked do
    let mut a := Array.replicate 8 0
    for i in [0:8] do
      a[Tarn.wsub 7 i] := (← Pure.loadWord (Tarn.wmul 32 i))
    let mut x := 0
    let mut y := 0
    for i in [0:8] do
      x := Tarn.wadd (Tarn.wmul 3 x) a[i]
      y := Tarn.wxor y x
    return [x, y]
