/- Flags as conditions: two that are compared, one of two that an `if` picks,
   and one that is decided before the call. `swap` has the first two in a turn of
   a loop with one `if` after another, in the shapes of a swap of Uniswap V3. Its
   prices are not Uniswap's: a unit of the price costs one of the amount. -/
import Tarn.Tx.Dispatch

namespace Flags
open Tarn hiding dispatch
open Tarn.Tx

storage! Pool {
  price : U256,
  tick : I24,
  open_ : Bool,
  liquidity : U256,
  nets : Mapping I24 I256
}

error! Apart (p : Bool) (q : Bool)
error! PriceLimit (limit : U256)

/-! ### Two flags -/

/-- One bit of the second result for each test that holds. -/
@[external "same(bool,bool,uint256,uint256)(bool,uint256)"]
def same (p q : Bool) (x y : U256) : Tx (List Nat) := do
  let mut bits : U256 := 0
  if p == q then bits ← bits + (1 : U256)
  if p = decide (x < y) then bits ← bits + (2 : U256)
  if p != (q && x ≠ 0) then bits ← bits + (4 : U256)
  if p ≠ q ∧ x ≠ y then bits ← bits + (8 : U256)
  if (p == true) || (false = q) then bits ← bits + (16 : U256)
  return [boolWord (p == q),bits.val]

/-- Writes a flag that says whether two are apart. -/
@[external "agree(bool,uint256)"]
def agree (p : Bool) (x : U256) : Tx Unit := do
  let was ← Pool.open_.get
  Core.req (was == p) (Apart was p)
  Core.req (p = decide (x > 9)) []
  Pool.open_.set (p != decide (x = 10))

/-! ### One of two flags -/

@[external "either(bool,bool,uint256,uint256)(uint256)"]
def either (z p : Bool) (x y : U256) : Tx U256 := do
  Core.req (if z then x < y else y < x) []
  let up := if p then decide (x < 100) else decide (y < 100)
  let mut bits : U256 := 0
  if up && x ≠ 7 then bits ← bits + (1 : U256)
  if !up || z then bits ← bits + (2 : U256)
  if (if z then p else (if p then up else true)) then bits ← bits + (4 : U256)
  if (if z then x < 50 else p = up) ∧ y ≠ 8 then bits ← bits + (8 : U256)
  if (if p then z else up) == z then bits ← bits + (16 : U256)
  return bits

/-! ### Flags that are decided -/

/-- `x / d`, and one more where it is rounded up and something is left. -/
def share (up : Bool) (x d : U256) : Tx U256 := do
  Core.req (d ≠ 0) []
  Core.req (up || true) []
  let q ← x / d
  if up && (← x % d) ≠ 0 then return ← q + (1 : U256)
  return q

@[external "shares(uint256,uint256)(uint256,uint256)"]
def shares (x d : U256) : Tx (List Nat) := do
  let down ← share false x d
  let up ← share true x d
  return [down.val,up.val]

/-- `x` up to 5. A larger one reverts. -/
@[external "small(uint256)(uint256)"]
def small (x : U256) : Tx U256 := do
  Core.req true []
  if x > 5 ∨ False then Core.req (x ≠ 0 && false) (PriceLimit x)
  return x

/-! ### Such tests in a turn -/

/-- Goes from the price towards `limit`, ten units and one tick at a time. A
    tick that is reached changes the liquidity. -/
@[external "swap(bool,bool,uint256,uint256)(uint256,uint256,uint256)"]
def swap (zeroForOne exactIn : Bool) (amount limit : U256) : Tx (List Nat) := do
  let start ← Pool.price.get
  Core.req (if zeroForOne then limit < start else limit > start) (PriceLimit limit)
  let mut left := amount
  let mut price := start
  let mut out : U256 := 0
  let mut tick ← Pool.tick.get
  let mut liquidity ← Pool.liquidity.get
  for _ in [0:8] do
    if left = 0 ∨ price = limit then break
    let next ← if zeroForOne then price - (10 : U256) else price + (10 : U256)
    let past := if zeroForOne then next < limit else next > limit
    let target := if past then limit else next
    let room ← if zeroForOne then price - target else target - price
    let whole := decide (left ≥ room)
    let used := if whole then room else left
    if zeroForOne == exactIn then out ← out + used else out ← out + liquidity
    left ← left - used
    if zeroForOne then price ← price - used else price ← price + used
    if whole && !past then
      let net ← Pool.nets.get tick
      if (if exactIn then net > 0 else zeroForOne) && liquidity ≠ 0 then
        liquidity ← liquidity + (← net.toU256)
      tick ← if zeroForOne then tick - (1 : I24) else tick + (1 : I24)
  Pool.price.set price
  Pool.tick.set tick
  Pool.liquidity.set liquidity
  return [left.val,out.val,price.val]

tx_dispatch dispatch [same,agree,either,shares,small,swap]

end Flags
