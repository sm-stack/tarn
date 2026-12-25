/- What a method of `interface!` with more than one `bytes`, or with one that
   is not last, means without the macro. One that comes last is as before. -/
import Tarn.Tx.Schema
import Tarn.Tx.DynamicProof

namespace Test.Tx.Interface
open Tarn Tarn.Tx Tarn.Surface

interface! Guard {
  "check(address,bytes,bytes)()" (who : Address) (a : CallBytes) (b : CallBytes) : Unit
  "one(address,bytes)()" (who : Address) (a : CallBytes) : Unit
  "mid(bytes,uint256)(uint256)" (a : CallBytes) (n : U256) : U256
  "none(uint256)()" (n : U256) : Unit }

example (c who : Address) (a b : CallBytes) : Guard.check c who a b = (do
    let da ← a.bytes
    let db ← b.bytes
    let size ← codeSize c.val
    Core.req (decide (size ≠ 0)) []
    let left ← gas
    let r ← call c.val 0 left (bytesOf 4 Guard.check.selector ++ encoded [.word who.val,.ofBytes da,.ofBytes db])
    succeed r
    pure ()) := rfl

example (c : Address) (a : CallBytes) (n : U256) : Guard.mid c a n = (do
    let da ← a.bytes
    let left ← gas
    let r ← call c.val 0 left (bytesOf 4 Guard.mid.selector ++ encoded [.ofBytes da,.word n.val])
    succeed r
    let size ← replySize r.2
    Core.req (decide (32 ≤ size)) []
    (replyWord r.2 0 >>= fun w => pure w)) := rfl

example (c who : Address) (a : CallBytes) : Guard.one c who a = (do
    let input ← Tx.forward Guard.one.selector [who.val] a
    let size ← codeSize c.val
    Core.req (decide (size ≠ 0)) []
    let left ← gas
    let r ← call c.val 0 left input
    succeed r
    pure ()) := rfl

example (c : Address) (n : U256) : Guard.none c n = (do
    let size ← codeSize c.val
    Core.req (decide (size ≠ 0)) []
    let left ← gas
    let r ← call c.val 0 left (callData Guard.none.selector [n.val])
    succeed r
    pure ()) := rfl

-- As `cast sig` gives them.
#guard Guard.check.selector == 0x35a1a96c && Guard.mid.selector == 0x948122fc
end Test.Tx.Interface
