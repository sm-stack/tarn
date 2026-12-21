/- Open execution trees and the Tx interpretation of Core. No world or gas
   oracle is needed to construct a tree. Reverts discard the entire frame.

   Frozen v1 starts after message setup, as in an EthLib execution frame.
   pre.store.balance already includes the incoming cd.value transfer.
   DELEGATECALL, CREATE, CREATE2, SELFDESTRUCT, GAS, BALANCE(addr) and
   CALL with gas ≠ 2^256 - 1 remain stuck in v1. -/
import Tarn.Core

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

structure Request where
  addr : Nat
  value : Nat
  input : List Nat

inductive Reply where
  | failed (data : List Nat)
  | ok (data : List Nat) (store : Store) (addedLogs : List Log)

inductive RunWith (α : Type) where
  | pure (a : α) (own : Own)
  | raw (data : List Nat) (own : Own)
  | reverts (data : List Nat)
  | halts
  | calls (req : Request) (own : Own) (next : Reply → RunWith α)
  | asks (req : Request) (own : Own) (next : Bool → List Nat → RunWith α)

abbrev Run := RunWith (List Nat)
abbrev Run.returns := @RunWith.pure (List Nat)

variable {α β γ : Type}

def Run.bind (r : RunWith α) (k : α → Own → RunWith β) : RunWith β :=
  match r with
  | .pure a s => k a s
  | .raw b s => .raw b s
  | .reverts b => .reverts b
  | .halts => .halts
  | .calls q s f => .calls q s fun a => bind (f a) k
  | .asks q s f => .asks q s fun b d => bind (f b d) k

theorem Run.bind_pure (r : RunWith α) : bind r .pure = r := by
  induction r <;> simp only [bind, *]

theorem Run.bind_assoc (r : RunWith α) (k : α → Own → RunWith β)
    (g : β → Own → RunWith γ) :
    bind (bind r k) g = bind r (fun x s => bind (k x s) g) := by
  induction r <;> simp only [bind, *]

def Tx (α : Type) := TxCall → Own → RunWith α

instance : Monad Tx where
  pure a := fun _ s => .pure a s
  bind x k := fun cd s => Run.bind (x cd s) (fun a => k a cd)

theorem Tx.pure_bind (a : α) (k : α → Tx β) :
    (pure a >>= k) = k a := by rfl

theorem Tx.bind_pure (x : Tx α) : (x >>= pure) = x := by
  funext cd s
  exact Run.bind_pure (x cd s)

theorem Tx.bind_assoc (x : Tx α) (k : α → Tx β) (g : β → Tx γ) :
    ((x >>= k) >>= g) = (x >>= fun a => k a >>= g) := by
  funext cd s
  exact Run.bind_assoc (x cd s) (fun a => k a cd) (fun b => g b cd)

instance lawfulTx : LawfulMonad Tx := LawfulMonad.mk' Tx
  (fun x => Tx.bind_pure x) Tx.pure_bind Tx.bind_assoc

-- A handler restarts from the saved state. An exceptional halt is uncatchable.
def Run.recover (r : RunWith α) (k : List Nat → RunWith α) : RunWith α :=
  match r with
  | .reverts b => k b
  | .calls q s f => .calls q s fun a => recover (f a) k
  | .asks q s f => .asks q s fun b d => recover (f b d) k
  | other => other

instance : MonadExceptOf (List Nat) Tx where
  throw e := fun _ _ => .reverts e
  tryCatch x k := fun cd s => Run.recover (x cd s) (fun e => k e cd s)

def turns (f : Nat → α → Tx (ForInStep α)) : Nat → α → Tx α
  | 0, a => pure a
  | n+1, a => f (n+1) a >>= fun
    | .done b => pure b
    | .yield b => turns f n b

instance : MonadTarn Tx where
  turns := turns
  readCall f := fun cd s => .pure (f cd.toCall) s

instance (priority := high) : ForIn Tx Std.Legacy.Range Nat where
  forIn r init f := Core.forLoop r.size init fun i a =>
    f (r.start + i * r.step) a >>= fun
      | .done b => pure (.brk b)
      | .yield b => pure (.cont b)

def hashPair (cd : TxCall) (key base : Nat) : Nat :=
  cd.chain.hash (bytesOf 32 (key % W) ++ bytesOf 32 (base % W)) % W

def mappingKey (k : Nat) : Tx Nat := fun cd pre => .pure (hashPair cd k 0) pre

def caller : Tx Nat := fun cd s => .pure cd.sender s
def address : Tx Nat := fun cd s => .pure (cd.self % 2^160) s
def sload (k : Nat) : Tx Nat := fun _ s => .pure (s.slot k % W) s
def tload (k : Nat) : Tx Nat := fun _ s => .pure (s.temp k % W) s

def write (f : Own → Own) : Tx Unit := fun cd s =>
  if cd.static then .halts else .pure () (f s)

def sstore (k v : Nat) : Tx Unit := write (·.sstore k v)
def tstore (k v : Nat) : Tx Unit := write (·.tstore k v)
def emit (l : Log) : Tx Unit := write (·.emit l)

def call (req : Request) : Tx (Bool × List Nat) := fun cd s =>
  if cd.static && req.value > 0 then .halts else
  .calls { req with addr := req.addr % 2^160 } s fun
    | .failed d => .pure (false, d) s
    | .ok d st added => .pure (true, d) (s.afterCall st added)

-- An open STATICCALL. The bytecode proof must discharge isOpen.
def ask (addr : Nat) (input : List Nat) : Tx (Bool × List Nat) := fun _ s =>
  .asks ⟨addr % 2^160, 0, input⟩ s fun b d => .pure (b, d) s

end Tarn.Tx
