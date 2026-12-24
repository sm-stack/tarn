import Tarn.Prelude
open Tarn Tarn.Prelude

/-- `t` is `c` itself or a new array, and `c` is read after a write to
`t`. The reader makes a loop of no turn or one of this choice. -/
@[external "chosen(uint256,uint256)(uint256,uint256)"]
def chosen (n v : Word) : May (Word × Word) := kernel_do
  let mut c := zeros (wand n 63)
  c[0] := 7
  let mut t := if c.size == 40 then c else zeros 40
  t[0] := v
  return (t[0]!, c[0]!)
