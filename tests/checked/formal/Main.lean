/- Checked `*`, `/` and `%` and the comparisons of words and addresses, in
   each kind of method. Written as a first contract is: no `set_option`, no
   `tx_inline`, and a name of the file wherever one helps. -/
import Tarn.Tx.Dispatch

open Tarn hiding dispatch
open Tarn.Tx

storage! Desk { owner : Address, price : U256, sold : U256 }

error! TooMany (asked : U256) (limit : U256)
error! NotOwner (who : Address)

event! Sold (indexed buyer : Address) (count : U256) (cost : U256)

def LIMIT : U256 := 1000
def PERCENT : U256 := 100

/-! ### One operator at a time -/

@[external "mul(uint256,uint256)(uint256)"]
def mul (a b : U256) : Tx U256 := tarn_do
  let c ← a * b
  return c

@[external "div(uint256,uint256)(uint256)"]
def div (a b : U256) : Tx U256 := tarn_do
  let c ← a / b
  return c

@[external "mod(uint256,uint256)(uint256)"]
def mod (a b : U256) : Tx U256 := tarn_do
  let c ← a % b
  return c

/-- Each can fail, and the first that does decides the code of the panic. -/
@[external "mix(uint256,uint256,uint256)(uint256)"]
def mix (a b c : U256) : Tx U256 := tarn_do
  let sum ← a + b
  let all ← sum * c
  let part ← all / b
  let rest ← all % a
  let out ← part - rest
  return out

/-- A literal other than zero leaves no test for zero. -/
@[external "literals(uint256)(uint256)"]
def literals (x : U256) : Tx U256 := tarn_do
  let a ← x * (3 : U256)
  let b ← (5 : U256) * x
  let c ← a / (7 : U256)
  let d ← b % PERCENT
  let out ← c + d
  return out

/-- A product that a loop carries. -/
@[external "product(uint256[])(uint256)"]
def product (xs : CallArray U256) : Tx U256 := tarn_do
  let mut all : U256 := 1
  for i in [0:xs.len] do
    let x ← xs.item i
    all ← all * x
  return all

/-! ### Comparisons -/

/-- One bit for each of `<`, `≤`, `>`, `≥`, `=` and `≠` that holds. -/
@[external "rank(uint256,uint256)(uint256)"]
def rank (a b : U256) : Tx U256 := tarn_do
  let mut bits : U256 := 0
  if a < b then bits ← bits + (1 : U256)
  if a ≤ b then bits ← bits + (2 : U256)
  if a > b then bits ← bits + (4 : U256)
  if a ≥ b then bits ← bits + (8 : U256)
  if a = b then bits ← bits + (16 : U256)
  if a ≠ b then bits ← bits + (32 : U256)
  return bits

/-- The same tests as `Bool`, with literals, and of two addresses. -/
@[external "within(uint256,address)(bool)"]
def within (x : U256) (who : Address) : Query (List Nat) := tarn_do
  let owner ← Desk.owner.get
  if x > 10 && x <= LIMIT && x != 500 && !(who == owner) && who != 0 then return [1]
  return [0]

/-! ### A method of each kind, with helpers -/

def cost (count : U256) : Tx U256 := tarn_do
  let price ← Desk.price.get
  let all ← price * count
  return all

/-- A helper that uses another. -/
def fairCost (count : U256) : Tx U256 := tarn_do
  Core.req (count ≤ LIMIT) (TooMany count LIMIT)
  let all ← cost count
  return all

def onlyOwner : Tx Unit := tarn_do
  let sender ← caller
  let owner ← Desk.owner.get
  Core.req (owner = Address.ofWord sender) (NotOwner (Address.ofWord sender))

@[external "sell(uint256)(uint256)"]
def sell (count : U256) : Tx U256 := tarn_do
  onlyOwner
  let all ← fairCost count
  let old ← Desk.sold.get
  let new ← old + count
  Desk.sold.set new
  let sender ← caller
  Sold.emit (Address.ofWord sender) count all
  return all

@[external "average(uint256)(uint256)"]
def average (total : U256) : View U256 := tarn_do
  let sold ← Desk.sold.get
  let each ← total / sold
  return each

@[external "discount(uint256)(uint256)"]
def discount (rate : U256) : Query U256 := tarn_do
  Core.req (rate ≤ PERCENT) (TooMany rate PERCENT)
  let price ← Desk.price.get
  let cut ← price * rate
  let off ← cut / PERCENT
  return off

tx_dispatch dispatch [mul, div, mod, mix, literals, product, rank, within, sell, average, discount]
