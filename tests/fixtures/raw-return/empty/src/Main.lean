/- An entry that returns no bytes: a call of it returns or reverts. -/
import Tarn.Prelude
open Tarn.Surface

/-- More than 64 reverts with one byte. -/
def checked : Pure (RawReturn 0) := tarn_do
  if (← Pure.loadWord 0) > 64 then throw [7]
  return []
