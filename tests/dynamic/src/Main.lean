/- Arrays and bytes of any length: read from the calldata, and written behind
   one another for what is hashed, logged, sent and returned. The contract is
   made for the checker's rules and does nothing useful but `getOwners`, which
   is Safe's. -/
import Tarn

open Tarn hiding dispatch
open Tarn.Tx

storage! Safe {
  owners : Mapping Address Address,
  ownerCount : U256
}

/-- The topics of the two events, logged by hand. tests/encode has them by `event!`. -/
abbrev ANNOUNCED : Nat := 0xdc6bc9ac0bff426ccbc189bf0fdaec2388796599a713b088831b99567bb431ec
abbrev NOTE : Nat := 0x734e9c84e310847bb199e0aa093edd20dbba1bd5f9c17d2800fba7347e142693

interface! IGuard {
  "check(address,bytes,bytes)()" (who : Address) (a : CallBytes) (b : CallBytes) : Unit
}

/-- The sum of the storage words that the caller names. -/
def total (slots : CallArray Bytes32) : Tx (List Nat) := tarn_do
  let mut sum : U256 := 0
  for i in [0:slots.len] do
    let slot ← slots.item i
    let x ← readSlot slot.val
    sum ← sum + x
  return [sum.val]

/-- The same word in each of them. -/
def fill (slots : CallArray Bytes32) (x : U256) : Tx (List Nat) := tarn_do
  for i in [0:slots.len] do
    let slot ← slots.item i
    sstore slot.val x.val
  return []

/-- Those words, in the order of their slots. Solidity's decoder refuses the
    same lengths. -/
def extSloads (slots : CallArray Bytes32) : Tx (List Nat) := tarn_do
  let mut out : List Nat := []
  for i in [0:slots.len] do
    let slot ← slots.item i
    let x ← readSlot slot.val
    out := out ++ [x.val]
  returnBytes (encoded [.ofWords out])

/-- The owners of a Safe from its linked list, which 1 starts and ends. A list
    that is too short is filled with zeros, and one that is too long panics as
    Solidity's array does. A count of 2^64 or more reverts with no data, where
    `new address[](n)` panics with 0x41. -/
def getOwners : Tx (List Nat) := tarn_do
  let n ← Safe.ownerCount.get
  Core.req (decide (n.val < 2^64)) []
  let mut cur ← Safe.owners.get (1 : Address)
  let mut out : List Nat := []
  for _ in [0:n.val] do
    if cur = (1 : Address) then
      out := out ++ [0]
    else
      out := out ++ [cur.val]
      cur ← Safe.owners.get cur
  Core.req (cur = (1 : Address)) (Surface.panicPayload 0x32)
  returnBytes (encoded [.ofWords out])

/-- What each account holds, asked for while the list is written. -/
def balances (who : CallArray Address) : Tx (List Nat) := tarn_do
  let mut out : List Nat := []
  for i in [0:who.len] do
    let a ← who.item i
    let x ← Tx.balance a.val
    out := out ++ [x]
  returnBytes (encoded [.ofWords out])

/-- `event Announced(address[] who)`. -/
def announce (who : CallArray Address) : Tx (List Nat) := tarn_do
  let mut out : List Nat := []
  for i in [0:who.len] do
    let a ← who.item i
    out := out ++ [a.val]
  logBytes [ANNOUNCED] (encoded [.ofWords out])
  return []

/-- `event Note(bytes data)`. -/
def note (data : CallBytes) : Tx (List Nat) := tarn_do
  logBytes [NOTE] (encoded [.ofBytes (← data.bytes)])
  return []

def digest (data : CallBytes) : Tx (List Nat) := tarn_do
  let h ← hashBytes (← data.bytes)
  return [h]

def digestPart (data : CallBytes) (i n : U256) : Tx (List Nat) := tarn_do
  let part ← data.slice i.val n.val
  let h ← hashBytes (← part.bytes)
  return [h]

def part (data : CallBytes) (i n : U256) : Tx (List Nat) := tarn_do
  let part ← data.slice i.val n.val
  returnBytes (encoded [.ofBytes (← part.bytes)])

def wordIn (data : CallBytes) (i : U256) : Tx (List Nat) := tarn_do
  let w ← data.wordAt i.val
  return [w.val]

def twice (a b : CallBytes) : Tx (List Nat) := tarn_do
  returnBytes (encoded [.ofBytes (← a.bytes), .ofBytes (← b.bytes)])

/-- `guard.check(address(this), a, b)`, with the guard's error if it fails. -/
def ask (guard : Address) (a b : CallBytes) : Tx Unit := tarn_do
  let self := Address.ofWord (← address)
  IGuard.check guard self a b

contract dispatch [total "total(bytes32[] slots)(uint256)", fill "fill(bytes32[] slots, uint256 x)()", extSloads "extSloads(bytes32[] slots)(bytes32[])", getOwners "getOwners()(address[])", balances "balances(address[] who)(uint256[])", announce "announce(address[] who)()", note "note(bytes data)()", digest "digest(bytes data)(bytes32)", digestPart "digestPart(bytes data, uint256 i, uint256 n)(bytes32)", part "part(bytes data, uint256 i, uint256 n)(bytes)", wordIn "wordOf(bytes data, uint256 i)(uint256)", twice "twice(bytes a, bytes b)(bytes,bytes)", ask "ask(address guard, bytes a, bytes b)()"]
