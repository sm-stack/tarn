/- A loop that keeps more words than a DUP or a SWAP reaches, with one join
   after another in its turn. A turn reads each of the words, so no order of
   them alone brings each within reach. -/
import Tarn.Tx.Dispatch

open Tarn hiding dispatch
open Tarn.Tx

namespace Turns

storage! Pool {
  p0 : U256, p1 : U256, p2 : U256, p3 : U256, p4 : U256, p5 : U256, p6 : U256,
  p7 : U256, p8 : U256, p9 : U256, p10 : U256, p11 : U256, p12 : U256, p13 : U256,
  x0 : U256, x1 : U256, x2 : U256, x3 : U256, x4 : U256, x5 : U256, x6 : U256, x7 : U256
}

/-- Fourteen words that no turn changes, eight that a turn carries and the
    index, beside the two words of the call that a turn reads. -/
@[external "walk(uint256,uint256)(uint256,uint256)"]
def walk (a b : U256) : Tx (List Nat) := do
  let p0 ← Pool.p0.get
  let p1 ← Pool.p1.get
  let p2 ← Pool.p2.get
  let p3 ← Pool.p3.get
  let p4 ← Pool.p4.get
  let p5 ← Pool.p5.get
  let p6 ← Pool.p6.get
  let p7 ← Pool.p7.get
  let p8 ← Pool.p8.get
  let p9 ← Pool.p9.get
  let p10 ← Pool.p10.get
  let p11 ← Pool.p11.get
  let p12 ← Pool.p12.get
  let p13 ← Pool.p13.get
  let mut x0 ← Pool.x0.get
  let mut x1 ← Pool.x1.get
  let mut x2 ← Pool.x2.get
  let mut x3 ← Pool.x3.get
  let mut x4 ← Pool.x4.get
  let mut x5 ← Pool.x5.get
  let mut x6 ← Pool.x6.get
  let mut x7 ← Pool.x7.get
  for i in [0:3] do
    if x0 < p0 then
      let s ← x0 + p1
      x0 := s
    else
      let s ← x1 + p2
      x1 := s
    if x1 < a then
      let s ← x2 + p3
      x2 := s
    else
      let s ← x3 + p4
      x3 := s
    if x2 < p5 then
      let s ← x4 + b
      x4 := s
    else
      let s ← x5 + p6
      x5 := s
    if x3 < p7 then
      let s ← x6 + p8
      x6 := s
    else
      let s ← x7 + p9
      x7 := s
    if x4 < p10 then
      let s ← x1 + x5
      x1 := s
    else
      let s ← x0 + a
      x0 := s
    if x5 < p11 then
      let s ← x2 + p12
      x2 := s
    else
      let s ← x3 + x6
      x3 := s
    if x6 < p13 then
      let s ← x7 + p1
      x7 := s
    else
      let s ← x4 + p3
      x4 := s
    if x7 < b then
      let s ← x5 + p0
      x5 := s
    else
      let s ← x6 + x1
      x6 := s
    sstore i x5.val
  Pool.x0.set x0
  Pool.x1.set x1
  Pool.x2.set x2
  Pool.x3.set x3
  Pool.x4.set x4
  Pool.x5.set x5
  Pool.x6.set x6
  Pool.x7.set x7
  return [x0.val, x7.val]

end Turns

open Turns

tx_dispatch dispatch [Turns.walk]
