/- Tables of constants. Each lies once behind the code, before the initcode of
   a child and an immutable word, and one CODECOPY reads an entry of it. The
   entries have the width of the largest: one byte, two, or a whole word. An
   index is masked, tested or known, and a read stands alone, in a loop, before
   the words of a hash and while a list is written. -/
import Tarn.Tx.Constructor
import Tarn.Surface.Table

open Tarn hiding dispatch
open Tarn.Tx Tarn.Surface

namespace Tables

event! Picked (indexed place : U256) (value : U256)

immutables! Config { start : U256 }

/-- Initcode that returns the word after it as code. -/
def child : List Nat := [0x60,0x20,0x60,0x0c,0x5f,0x39, 0x60,0x20,0x5f,0xf3,0x00,0x00]

-- The alphabet of Base64, a byte each.
table! alphabet : Array Nat :=
  ("ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/".toList.map Char.toNat).toArray

-- The days of a common year before each month, two bytes each.
table! days : Array Nat := #[0,31,59,90,120,151,181,212,243,273,304,334]

-- Powers of ten, a word each, up to the last below 2^256.
table! tens : Array Nat := (Array.range 78).map (10 ^ ·)

-- Zeros at the end of a table are bytes of it: what follows counts on them.
table! rates : Array Nat := #[500,0,3000,0,0]

/-! ### One entry -/

/-- The mask is the test of the index. -/
@[external "letter(uint256)(uint256)"]
def letter (x : U256) : Tx U256 := do
  return .ofNat (← Core.tableGet alphabet (x &&& 63).val)

/-- Past the last entry is a Panic(0x32). -/
@[external "power(uint256)(uint256)"]
def power (n : U256) : Query U256 := do
  return .ofNat (← Core.tableGet tens n.val)

/-- A known index is no read, and an own test makes that of the table go. -/
@[external "day(uint256,uint256)(uint256)"]
def day (month date : U256) : Tx U256 := do
  let first ← Core.tableGet days 1
  let before ← Core.tableGet days month.val
  let sum ← (Word256.ofNat before : U256) + date
  sum + (Word256.ofNat first : U256)

/-! ### Between other steps -/

/-- A turn reads the table that `letter` reads. -/
@[external "encode(uint256)(uint256)"]
def encode (x : U256) : Tx U256 := do
  let mut rest := x
  let mut out : U256 := 0
  for _ in [0:4] do
    let c ← Core.tableGet alphabet (rest &&& 63).val
    out := (out <<< 8) ||| .ofNat c
    rest := rest >>> 6
  return out

/-- The first word of memory has an entry and then the word of a hash. -/
@[external "digest(uint256,uint256)(uint256,uint256)"]
def digest (n x : U256) : Tx (List Nat) := do
  let a ← hashBytes (wordsBytes [x.val,n.val])
  let rate ← Core.tableGet rates n.val
  Picked.emit n (.ofNat rate)
  let b ← hashBytes (wordsBytes [x.val,rate])
  return [a,b]

/-- A read while a list is written. -/
@[external "powers(uint256[] xs)(uint256[])"]
def powers (xs : CallArray U256) : Tx (List Nat) := do
  let mut out : List Nat := []
  for i in [0:xs.len] do
    let x ← xs.item i
    out := out ++ [← Core.tableGet tens x.val]
  returnBytes (encoded [.ofWords out])

/-! ### What lies behind the tables -/

@[external "start()(uint256)"]
def start : Tx U256 := Config.start

/-- A child whose code is an entry. -/
@[external "make(uint256)(address)"]
def make (n : U256) : Tx (List Nat) := do
  let word ← Core.tableGet tens n.val
  let r ← Tx.create 0 none (embed child [word])
  return [← installed r]

tx_dispatch dispatch [letter,power,day,encode,digest,powers,start,make]

/-- The constructor has a table of its own code, before the runtime. -/
def construct (n : U256) : Tx (List Nat) := do
  return Config.words (.ofNat (← Core.tableGet tens n.val))

tx_constructor create := construct

end Tables
