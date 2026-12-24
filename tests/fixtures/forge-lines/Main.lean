/- One failure of each kind, each on a line of its own. The number in the name
   of a test of `Lines.t.sol` is that of the line which it has to name. -/
import Tarn.Tx.Dispatch
import Tarn.Tx.Constructor

open Tarn hiding dispatch
open Tarn.Tx

storage! S { a : U256, b : U256 }
error! Low (value : U256) (least : U256)
error! High (value : U256)

interface! IOther { "ping()(uint256)" : U256 }

@[internal]
def ratio (x y : U256) : Query U256 := tarn_do
  let q ← x / y
  return q

@[external "two(uint256,uint256,uint256)(uint256)"]
def two (x y z : U256) : Tx U256 := tarn_do
  let p ← x / y
  let q ← x % z
  let r ← ratio p q
  return r

@[external "sides(uint256,uint256)(uint256)"]
def sides (x y : U256) : Tx U256 := tarn_do
  if x < y then
    Core.req (10 < x) (Low x 10)
    S.a.set x
  else
    Core.req (20 < y) (Low y 20)
    S.b.set y
  Core.req (x < 1000) (High x)
  let s ← x + y
  Core.req (s ≠ 77) []
  return s

@[external "sum(uint256[],uint256)(uint256)"]
def sum (xs : CallArray U256) (d : U256) : Tx U256 := tarn_do
  let mut total : U256 := 0
  for i in [0:xs.len] do
    let x ← xs.item i
    let y ← x / d
    Core.req (y < 100) (High y)
    total ← total + y
  let last ← xs.item 3
  total ← total - last
  return total

@[external "pay()(uint256)", payable]
def pay : Tx U256 := tarn_do
  let v ← received
  Core.req (5 < v) []
  return v

@[external "relayed(address)(uint256)"]
def relayed (to : Address) : Tx U256 := tarn_do
  let v ← S.a.get
  let r ← Tx.call to.val 0 50000 []
  Core.req r.1 (High 1)
  return v

@[external "passed(address)(uint256)"]
def passed (to : Address) : Tx U256 := tarn_do
  let n ← IOther.ping to
  return n

@[payable]
def take : Tx Unit := tarn_do
  let v ← received
  Core.req (3 < v) (High v)

def other : Tx Unit := tarn_do
  let a ← S.a.get
  Core.req (a = 9) (Low a 9)

@[external "early(uint256,uint256)(uint256)"]
def early (x y : U256) : Tx U256 := tarn_do
  if x < y then
    Core.req (10 < x) (High 1)
  else
    Core.req (20 < y) (High 2)
    return 5
  S.a.set x
  Core.req (x < 1000) (High 3)
  return x

@[external "narrow(uint256,uint256)(uint128)"]
def narrow (x y : U256) : Tx U256 := tarn_do
  Core.req (x ≠ 7) []
  S.a.set x
  let s ← x + y
  return s

/-- The smaller of two, tested on each way. -/
@[external "least(address,uint256,uint256)(uint64)"]
def least (who : Address) (x y : U256) : Tx U256 := tarn_do
  Core.req (who ≠ (0 : Address)) []
  if x < y then
    return x
  else
    return y

/- The table would test the same once more, so what fails is written here. -/
@[external "bounded(uint256)(uint8)"]
def bounded (x : U256) : Tx U256 := tarn_do
  Core.req (x ≤ 255) []
  return x

@[external "pick(uint256[])(uint8)"]
def pick (xs : CallArray U256) : Tx U256 := tarn_do
  let x ← xs.item 0
  return x

@[external "never()(uint8)"]
def never : View U256 := return 300

tx_dispatch dispatch [two, sides, sum, pay, relayed, passed, early, narrow, least,
  bounded, pick, never] receive take fallback other

def construct : Tx Unit := S.a.set 0
tx_constructor create := construct
