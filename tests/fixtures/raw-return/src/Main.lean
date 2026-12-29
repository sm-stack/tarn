/- An entry that returns 40 bytes: a word and the first eight bytes of another. -/
import Tarn.Prelude
open Tarn.Surface

/-- The type that the entry returns, by another name. -/
abbrev Out := RawReturn 40

/-- The sum of `n` words modulo a prime, then `n` as eight bytes. More than
    64 words revert with one byte. -/
def total : Pure Out := tarn_do
  let n ← Pure.loadWord 0
  if n > 64 then throw [7]
  let mut sum := 0
  for i in [0:n] do
    sum := Tarn.waddmod sum (← Pure.loadWord (Tarn.wadd 32 (Tarn.wmul 32 i))) 2130706433
  return [sum, Tarn.wshl 192 n]
