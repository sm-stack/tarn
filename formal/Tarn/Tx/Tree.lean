/- What a frame starts from, what it can ask of its environment, and the
   tree of what it does with each answer. Definitions only, over Lang: the
   monad and its actions are in Run.

   No world or gas oracle is needed to construct a tree. The types are
   frozen for the whole EVM (v2). They start after message setup, as in an
   EthLib execution frame: pre.store.balance already includes the incoming
   cd.value transfer. Gas is an oracle. A call records its gas operand, GAS
   is a question, and no result says out of gas. A type without a rule in
   Machine has no execution yet. -/
import Tarn.Lang

namespace Tarn.Tx

structure BlockCtx where
  timestamp : Nat
  number : Nat
  chainid : Nat
  coinbase : Nat
  basefee : Nat
  prevrandao : Nat
  gasprice : Nat
  origin : Nat
  gaslimit : Nat
  blobbasefee : Nat
  /-- Osaka BLOCKHASH result, including the 256-ancestor window check. -/
  blockhash : Nat → Nat
  /-- BLOBHASH result, zero at an index past the transaction's blobs. -/
  blobhash : Nat → Nat
  /-- SLOTNUM of EIP-7843 (Glamsterdam). No rule reads it yet. -/
  slotnum : Nat := 0

structure TxCall extends Call where
  caller : Nat
  static : Bool
  self : Nat
  blockCtx : BlockCtx

def TxCall.sender (cd : TxCall) : Nat := cd.caller % 2^160

structure Log where
  topics : List Nat
  data : List Nat

structure Store where
  slot : Nat → Nat
  temp : Nat → Nat
  balance : Nat

structure Own where
  store : Store
  logs : List Log

abbrev Own.slot (s : Own) := s.store.slot
abbrev Own.temp (s : Own) := s.store.temp
def Own.afterCall (s : Own) (st : Store) (added : List Log) : Own :=
  ⟨st, s.logs ++ added⟩

def put (f : Nat → Nat) (k v : Nat) : Nat → Nat :=
  fun q => if q = k then v else f q

def Own.sstore (s : Own) (k v : Nat) : Own := { s with store.slot := put s.slot k v }
def Own.tstore (s : Own) (k v : Nat) : Own := { s with store.temp := put s.temp k v }
def Own.emit (s : Own) (l : Log) : Own := { s with logs := s.logs ++ [l] }

inductive Reply where
  | failed (data : List Nat)
  | ok (data : List Nat) (store : Store) (addedLogs : List Log)

inductive Created where
  | failed (data : List Nat)
  | ok (addr : Nat) (store : Store) (addedLogs : List Log)

/-- What a frame can ask of its environment. `gas` in a call is the
    operand, recorded and not interpreted. DELEGATECALL has no value. -/
inductive Question where
  | call (addr value gas : Nat) (input : List Nat)
  | callcode (addr value gas : Nat) (input : List Nat)
  | delegate (addr gas : Nat) (input : List Nat)
  | static (addr gas : Nat) (input : List Nat)
  | create (value : Nat) (salt : Option Nat) (initcode : List Nat)
  | gas
  | balance (addr : Nat)
  | codeSize (addr : Nat)
  | codeHash (addr : Nat)
  | code (addr : Nat)

/-- A static call cannot answer with a new own state. In a static frame
    the other calls still get a `Reply`, which allows more than the chain
    does. This is an `abbrev` so that instances see through it. -/
abbrev Question.Answer : Question → Type
  | .call .. | .callcode .. | .delegate .. => Reply
  | .static .. => Bool × List Nat
  | .create .. => Created
  | .code _ => List Nat
  | .gas | .balance _ | .codeSize _ | .codeHash _ => Nat

inductive RunWith (α : Type) where
  | pure (a : α) (own : Own)
  | raw (data : List Nat) (own : Own)
  | reverts (data : List Nat)
  | halts
  /-- SELFDESTRUCT. `own` is the state before the transfer: its balance
      is what the frame held before the sweep to `to`. -/
  | destroys (to : Nat) (own : Own)
  | ask (q : Question) (own : Own) (next : q.Answer → RunWith α)

abbrev Run := RunWith (List Nat)
abbrev Run.returns := @RunWith.pure (List Nat)

end Tarn.Tx
