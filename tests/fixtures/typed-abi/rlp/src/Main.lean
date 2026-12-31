import Tarn
open Tarn Tarn.Tx

-- One canonical short item. Lists are framed without decoding their children.
def parse (s : CallBytes) : Tx U256 := do
  Core.req (decide (s.len ≠ 0)) []
  let word ← argument s.off
  let tag := wbyte 0 word.val
  let n := wsub s.len 1
  if tag < 128 then
    Core.req (decide (n = 0)) []
    return 1
  if tag < 184 then
    Core.req (decide (n = wsub tag 128)) []
    if n = 1 then Core.req (decide (128 ≤ wbyte 1 word.val)) []
    return Word256.ofNat n
  Core.req (decide (192 ≤ tag) && decide (tag < 248) && decide (n = wsub tag 192)) []
  return Word256.ofNat (wadd 256 n)

contract RlpTable [parse "parse(bytes)(uint256)"]
