/- Statement definitions for read-only methods that ask other accounts.
   `View` cannot ask anything. `Query` can, but no question whose answer could
   bring a new state, and it has no way to write. -/
import Tarn.Tx.Calls

namespace Tarn.Tx
open Surface

/-- The questions that leave the account as it is. -/
def Question.reads : Question → Bool
  | .static .. | .gas | .balance _ | .codeSize _ | .codeHash _ | .code _ => true
  | _ => false

inductive Asking (α : Type) where
  | ok (a : α)
  | error (data : List Nat)
  | halts
  | ask (q : Question) (reads : q.reads = true) (next : q.Answer → Asking α)

def Asking.bind {α β : Type} (x : Asking α) (k : α → Asking β) : Asking β :=
  match x with
  | .ok a => k a
  | .error d => .error d
  | .halts => .halts
  | .ask q h f => .ask q h fun a => (f a).bind k

/-- As `Run.recover`: a revert goes to the handler, a halt does not. -/
def Asking.recover {α : Type} (x : Asking α) (k : List Nat → Asking α) : Asking α :=
  match x with
  | .ok a => .ok a
  | .error d => k d
  | .halts => .halts
  | .ask q h f => .ask q h fun a => (f a).recover k

/-- The same questions in a frame whose account is `s` throughout. -/
def Asking.run {α : Type} (s : Own) : Asking α → RunWith α
  | .ok a => .pure a s
  | .error d => .reverts d
  | .halts => .halts
  | .ask q _ f => .ask q s fun a => (f a).run s

def Query (α : Type) := TxCall → Own → Asking α

open Lean in
run_cmd modifyEnv fun env => Forward.actionTypes.addEntry env ``Query

def Query.toTx {α : Type} (x : Query α) : Tx α := fun cd s => (x cd s).run s

instance : Monad Query where
  pure a := fun _ _ => .ok a
  bind x k := fun cd s => (x cd s).bind fun a => k a cd s

instance : MonadExceptOf (List Nat) Query where
  throw e := fun _ _ => .error e
  tryCatch x k := fun cd s => (x cd s).recover fun e => k e cd s

-- The reader has no rule for a loop here.
instance : MonadTarn Query where
  turns f n a := n.rec (fun a => pure a) (fun r go a => f (r+1) a >>= fun
    | .done b => pure b
    | .yield b => go b) a
  readCall f := fun cd _ => .ok (f cd.toCall)

def View.toQuery {α : Type} (x : View α) : Query α := fun cd s =>
  match x cd s with
  | .ok a => .ok a
  | .error data => .error data

instance : MonadLift View Query := ⟨View.toQuery⟩
-- A view lifts to `Tx` directly.
instance (priority := low) : MonadLift Query Tx := ⟨Query.toTx⟩

def Query.static (addr gas : Nat) (input : List Nat) : Query (Bool × List Nat) := fun _ _ =>
  .ask (.static (addr % 2^160) gas input) rfl .ok
def Query.gas : Query Nat := fun _ _ => .ask .gas rfl fun g => .ok (g % W)
def Query.balance (addr : Nat) : Query Nat := fun _ _ => .ask (.balance (addr % 2^160)) rfl fun n => .ok (n % W)
def Query.codeSize (addr : Nat) : Query Nat := fun _ _ => .ask (.codeSize (addr % 2^160)) rfl fun n => .ok (n % W)
def Query.codeHash (addr : Nat) : Query Nat := fun _ _ => .ask (.codeHash (addr % 2^160)) rfl fun n => .ok (n % W)
def Query.codeWords (addr off n : Nat) : Query (Nat → U256) := fun cd _ =>
  let words bs := .ok fun i => if i < n then ⟨codeWord bs off i,codeWord_lt _ _ _⟩ else 0
  if (cd.chain.codeAt (addr % 2^160)).isEmpty then .ask (.code (addr % 2^160)) rfl words
  else words (cd.chain.codeAt (addr % 2^160))
def Query.replySize (data : List Nat) : Query Nat := fun _ _ => .ok (data.length % W)
def Query.replyWord (data : List Nat) (off : Nat) : Query U256 := fun _ _ =>
  if off + 32 ≤ data.length then .ok ⟨replyAt data off, replyAt_lt _ _⟩ else .halts
def Query.bubble {α : Type} (data : List Nat) : Query α := fun _ _ => .error (replyBytes data)
def Query.succeed (r : Bool × List Nat) : Query Unit := if r.1 then pure () else Query.bubble r.2

end Tarn.Tx
