-- SPDX-License-Identifier: MIT
import Statements

set_option maxRecDepth 16000

namespace SeaportSpec
open Tarn hiding dispatch
open Tarn.Tx Seaport
open Tarn.Surface hiding CallBytes


/-- The word of the guard is 1, as it is from the first step of a fill to its
    last. -/
def Guarded (s : Own) : Prop := s.temp REENTRANCY_GUARD_SLOT % W = 1

/-- The slot of an account's counter and that of an order's status. -/
def counterAt (cd : TxCall) (who : Nat) : Nat := hashPair cd who 0
def statusAt (cd : TxCall) (order : Nat) : Nat := hashPair cd order 1

/-- A status that lets its order be filled: not cancelled, and nothing of it is
    filled. -/
def Open (status : Nat) : Prop := OrderStatus.isCancelled.of status ≠ 1 ∧ OrderStatus.numerator.of status = 0

/-- Validated, not cancelled, and one part of one is filled. -/
def FILLED : Nat := 1 + 2^16 + 2^136

/-- What `incrementCounter` adds: the high half of the hash of the last block. -/
def stride (cd : TxCall) : Nat := cd.blockCtx.blockhash (wsub (cd.blockCtx.number % W) 1) % W / 2^128

/-- The counter of the sender after its stride. -/
def raised (cd : TxCall) (s : Own) : Nat := (stride cd + s.slot (counterAt cd cd.sender) % W) % W

/-- `CounterIncremented(uint256,address)` for the sender. -/
def counted (cd : TxCall) (s : Own) : Log :=
  ⟨[0x721c20121297512b72821b97f5326877ea8ecf4bb9948fea5bfcb6453074d37f,cd.sender],wordsBytes [raised cd s]⟩

/-- Every word of the storage but the one at `q` is as it was. -/
def But (q : Nat) (s t : Own) : Prop := ∀ k, k < W → k ≠ q → t.slot k % W = s.slot k % W

/-- Every word of transient storage is as it was. -/
def Still (s t : Own) : Prop := ∀ k, k < W → t.temp k % W = s.temp k % W

/-- A status after `cancel`: its low byte, `isValidated`, is 0 and the next one,
    `isCancelled`, is 1. The parts that are filled stay. -/
def dropped (status : Nat) : Nat := status - status % 2^16 + 2^8

/-- A status after `validate`: its low byte is 1. -/
def approved (status : Nat) : Nat := status - status % 2^8 + 1

/-- `order` is the hash of an order whose offerer or zone is the sender. -/
def Mine (cd : TxCall) (order : Nat) : Prop := ∃ offerer zone rest,
  order = cd.chain.hash (wordsBytes (ORDER_TYPEHASH :: offerer :: zone :: rest)) % W ∧
  (cd.sender = offerer ∨ cd.sender = zone)

/-- Each word of the storage is as it was, or is the status of an order that
    `P` is about and went through `f`. -/
def Each (cd : TxCall) (P : Nat → Nat → Prop) (f : Nat → Nat) (s t : Own) : Prop := ∀ k, k < W →
  t.slot k % W = s.slot k % W ∨
  ∃ order, k = statusAt cd order ∧ P order (s.slot k % W) ∧ t.slot k % W = f (s.slot k % W)

/-- What a call can have done to the storage, from `s` to `t`. -/
inductive Effect (cd : TxCall) (s t : Own) : Prop where
  /-- Nothing. -/
  | none (same : ∀ k, k < W → t.slot k % W = s.slot k % W)
  /-- The sender's own counter took its stride. -/
  | counter (new : t.slot (counterAt cd cd.sender) % W = raised cd s) (rest : But (counterAt cd cd.sender) s t)
  /-- One order that was open is filled. -/
  | filled (order : Nat) (before : Open (s.slot (statusAt cd order) % W)) (new : t.slot (statusAt cd order) % W = FILLED)
      (rest : But (statusAt cd order) s t)
  /-- Orders of the sender are cancelled. -/
  | cancelled (each : Each cd (fun order _ => Mine cd order) dropped s t)
  /-- Orders that were not cancelled count as validated. -/
  | validated (each : Each cd (fun _ status => OrderStatus.isCancelled.of status ≠ 1) approved s t)

/-- The runtime and the four words that its constructor wrote after it. -/
def Deployed (cd : TxCall) (words : List Nat) : Prop :=
  words.length = 128 ∧ cd.chain.codeAt (cd.self % 2^160) = Verified.code ++ words

end SeaportSpec
