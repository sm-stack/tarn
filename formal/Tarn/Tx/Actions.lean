/- Statement definitions for ordered actions and read-only methods. -/
import Tarn.Tx.Run
import Tarn.Tx.Image
import Tarn.Surface.Forward

namespace Tarn.Tx
open Surface

instance : HAdd U256 U256 (Tx U256) := ⟨Checked.add⟩
instance : HSub U256 U256 (Tx U256) := ⟨Checked.sub⟩

def boolWord (b : Bool) : Nat := if b then 1 else 0

/-- A field of a storage word. `mask` is as wide as the field. -/
def fieldOf (shift mask w : Nat) : Nat := wand (wshr shift w) mask

/-- The word with one field replaced. `keep` is zero where the field lies. -/
def withField (shift keep w v : Nat) : Nat := wor (wand w keep) (wshl shift v)

def U256.field (shift mask : Nat) (w : U256) : U256 :=
  ⟨fieldOf shift mask w.val,Nat.lt_of_le_of_lt Nat.and_le_left (by
    unfold wshr
    split
    · exact Nat.lt_of_le_of_lt (Nat.div_le_self ..) w.bound
    · decide)⟩

def argument (off : Nat) : Tx U256 := fun cd s =>
  .pure ⟨cd.toCall off, cd.toCall.word_lt off⟩ s

/-- The ether sent with the call, as a word with a type. -/
def received : Tx U256 := fun cd s => .pure ⟨callValue cd.toCall,Nat.mod_lt _ (by decide)⟩ s

/-- What the ABI decoder asks of one array element. -/
class Element (α : Type) where
  read : Nat → Tx α

instance : Element U256 := ⟨argument⟩
instance : Element Address := ⟨fun off => Core.callWord off >>= fun x =>
  Core.req (decide (x ≤ 2^160-1)) [] >>= fun _ => pure (Address.ofWord x)⟩

/-- Element `i` of a calldata array. An index past the end reverts with
    empty data, where Solidity gives Panic(0x32). -/
def _root_.Tarn.CallArray.item {α : Type} [Element α] (xs : CallArray α) (i : Nat) : Tx α :=
  Core.req (decide (i < xs.len)) [] >>= fun _ => Element.read (wadd xs.off (wmul 32 i))

def readSlot (key : Nat) : Tx U256 := fun _ s =>
  .pure ⟨s.slot key % W, Nat.mod_lt _ (by decide)⟩ s

def mappingSlot (keys : List Nat) (base : Nat) : Tx Nat := fun cd s =>
  .pure (keys.foldl (fun acc key => hashPair cd key acc) base) s

def selector (x : Nat) : Tx Nat := pure (wshr 224 x)
def logWord (topics : List Nat) (word : U256) : Tx Unit :=
  emit ⟨topics, bytesOf 32 (word.val % W)⟩

def logWords (topics data : List Nat) : Tx Unit := emit ⟨topics, wordsBytes data⟩

/-- Read-only computations have no output state or effect channel. -/
def View (α : Type) := TxCall → Own → May α

open Lean in
run_cmd modifyEnv fun env =>
  Forward.actionTypes.addEntry (Forward.actionTypes.addEntry env ``Tx) ``View

def View.toTx (x : View α) : Tx α := fun cd s =>
  match x cd s with
  | .ok a => .pure a s
  | .error data => .reverts data

def View.readSlot (key : Nat) : View U256 := fun _ s =>
  .ok ⟨s.slot key % W, Nat.mod_lt _ (by decide)⟩

instance : Monad View where
  pure a := fun _ _ => .ok a
  bind x k := fun cd s => (x cd s).bind fun a => k a cd s

instance : MonadExceptOf (List Nat) View where
  throw e := fun _ _ => .error e
  tryCatch x k := fun cd s => tryCatch (x cd s) fun e => k e cd s

instance : MonadLift Surface.Pure View where
  monadLift x := fun cd _ => x cd.toCall

instance : MonadLift View Tx := ⟨View.toTx⟩

def View.argument (off : Nat) : View U256 := fun cd _ =>
  .ok ⟨cd.toCall off, cd.toCall.word_lt off⟩
def View.caller : View Nat := fun cd _ => .ok cd.sender
def View.address : View Nat := fun cd _ => .ok (cd.self % 2^160)
def View.mappingSlot (keys : List Nat) (base : Nat) : View Nat := fun cd _ =>
  .ok (keys.foldl (fun acc key => hashPair cd key acc) base)

def View.origin : View Nat := fun cd _ => .ok (cd.blockCtx.origin % W)
def origin : Tx Nat := View.origin.toTx
def View.gasprice : View Nat := fun cd _ => .ok (cd.blockCtx.gasprice % W)
def gasprice : Tx Nat := View.gasprice.toTx
def View.blockhash (i : Nat) : View Nat := fun cd _ => .ok (cd.blockCtx.blockhash i % W)
def blockhash (i : Nat) : Tx Nat := (View.blockhash i).toTx
def View.coinbase : View Nat := fun cd _ => .ok (cd.blockCtx.coinbase % W)
def coinbase : Tx Nat := View.coinbase.toTx
def View.timestamp : View Nat := fun cd _ => .ok (cd.blockCtx.timestamp % W)
def timestamp : Tx Nat := View.timestamp.toTx
def View.number : View Nat := fun cd _ => .ok (cd.blockCtx.number % W)
def number : Tx Nat := View.number.toTx
def View.prevrandao : View Nat := fun cd _ => .ok (cd.blockCtx.prevrandao % W)
def prevrandao : Tx Nat := View.prevrandao.toTx
def View.gaslimit : View Nat := fun cd _ => .ok (cd.blockCtx.gaslimit % W)
def gaslimit : Tx Nat := View.gaslimit.toTx
def View.chainid : View Nat := fun cd _ => .ok (cd.blockCtx.chainid % W)
def chainid : Tx Nat := View.chainid.toTx
def View.selfbalance : View Nat := fun _ s => .ok (s.store.balance % W)
def selfbalance : Tx Nat := View.selfbalance.toTx
def View.basefee : View Nat := fun cd _ => .ok (cd.blockCtx.basefee % W)
def basefee : Tx Nat := View.basefee.toTx
def View.blobbasefee : View Nat := fun cd _ => .ok (cd.blockCtx.blobbasefee % W)
def blobbasefee : Tx Nat := View.blobbasefee.toTx
/-- The versioned hash of blob `i` of the transaction, zero past the last. -/
def View.blobhash (i : Nat) : View Nat := fun cd _ => .ok (cd.blockCtx.blobhash i % W)
def blobhash (i : Nat) : Tx Nat := (View.blobhash i).toTx


/-! ### Calls of unknown code

`Run` has `call` and `static`. A reply is a status and the bytes that came
back. The address is cut to 160 bits, as the EVM does. -/

/-- The callee's code runs as this account, with its storage and balance.
    No theorem about this source says what it does. -/
def delegate (addr gas : Nat) (input : List Nat) : Tx (Bool × List Nat) := fun _ s =>
  .ask (.delegate (addr % 2^160) gas input) s fun
    | .failed d => .pure (false, d) s
    | .ok d st added => .pure (true, d) (s.afterCall st added)

/-- `delegate` with a value of its own, which stays in the account. -/
def callcode (addr value gas : Nat) (input : List Nat) : Tx (Bool × List Nat) := fun _ s =>
  .ask (.callcode (addr % 2^160) value gas input) s fun
    | .failed d => .pure (false, d) s
    | .ok d st added => .pure (true, d) (s.afterCall st added)

/-- What an account holds now. `selfbalance` is cheaper for the own one. -/
def balance (addr : Nat) : Tx Nat := fun _ s =>
  .ask (.balance (addr % 2^160)) s fun n => .pure (n % W) s

/-- The hash of an account's code now: zero for an account that is empty or
    not there, and the hash of no bytes for one that has only no code. -/
def codeHash (addr : Nat) : Tx Nat := fun _ s =>
  .ask (.codeHash (addr % 2^160)) s fun n => .pure (n % W) s

/-- How long the code of an account is now. Zero says that it has none yet
    or that it is under construction. More than zero does not say that a
    call runs this code: under EIP-7702 it can name another account's. -/
def codeSize (addr : Nat) : Tx Nat := fun _ s =>
  .ask (.codeSize (addr % 2^160)) s fun n => .pure (n % W) s

/-- What follows once the code of an account is known. `codeAt` has it, or
    it is a question. -/
def withCode {α : Type} (cd : TxCall) (addr : Nat) (s : Own) (k : List Nat → RunWith α) : RunWith α :=
  if (cd.chain.codeAt (addr % 2^160)).isEmpty then .ask (.code (addr % 2^160)) s k
  else k (cd.chain.codeAt (addr % 2^160))

/-- Word `i` of some bytes from offset `off` on, zeros past their end. -/
def codeWord (bs : List Nat) (off i : Nat) : Nat := loadWord (fun k => bs.getD k 0) (off + 32*i)

theorem codeWord_lt (bs : List Nat) (off i : Nat) : codeWord bs off i < W := Kernel.loadWord_lt _ _

/-- One EXTCODECOPY of `n` words of an account's code, from byte `off` on.
    The result gives word `i` of them, and zero past the last. -/
def codeWords (addr off n : Nat) : Tx (Nat → U256) := fun cd s =>
  withCode cd addr s fun bs => .pure (fun i => if i < n then ⟨codeWord bs off i,codeWord_lt _ _ _⟩ else 0) s

/-- SELFDESTRUCT. The frame succeeds and keeps what it wrote. The balance
    goes to `to`, and the code stays until the transaction ends. Whether the
    account is deleted then is not said here. -/
def destroy {α : Type} (to : Nat) : Tx α := fun cd s =>
  if cd.static then .halts else .destroys (to % 2^160) s

/-- CREATE, or CREATE2 where there is a salt. The answer is the address of
    the new contract, or zero and what the initcode reverted with. It is zero
    with no data too where the creation never started. In a static call and
    for initcode of more than 49152 bytes it halts.

    Nothing here says which address a chain gives or that the code there is
    what the initcode returned. -/
protected def create (value : Nat) (salt : Option Nat) (init : List Nat) : Tx (Nat × List Nat) := fun cd s =>
  if (cd.static || decide (49152 < init.length)) = true then .halts else
  .ask (.create value salt init) s fun
    | .failed d => .pure (0, d) s
    | .ok a st added => .pure (a % 2^160, []) (s.afterCall st added)

/-- The input of a typed call: the four bytes of the selector, then the
    argument words. -/
def callData (sel : Nat) (args : List Nat) : List Nat := bytesOf 4 sel ++ wordsBytes args

/-- All the calldata, to pass on. -/
def calldata : Tx (List Nat) := fun cd s => .pure (bytesAt cd.data 0 (cd.size % W)) s

/-- The bytes of a reply that RETURNDATASIZE counts. For a reply that a
    chain can give these are all of it (`replyBytes_eq`). -/
def replyBytes (data : List Nat) : List Nat := (data.take (data.length % W)).map (· % 256)

/-- The word at an offset of a reply. -/
def replyAt (data : List Nat) (off : Nat) : Nat := loadWord (fun i => (data.drop off).getD i 0) 0

theorem replyAt_lt (data : List Nat) (off : Nat) : replyAt data off < W := Kernel.loadWord_lt _ _

def replySize (data : List Nat) : Tx Nat := fun _ s => .pure (data.length % W) s

/-- RETURNDATACOPY of one word. Past the end of the reply it halts, so
    check `replySize` first to revert instead. -/
def replyWord (data : List Nat) (off : Nat) : Tx U256 := fun _ s =>
  if off + 32 ≤ data.length then .pure ⟨replyAt data off, replyAt_lt _ _⟩ s else .halts

/-- Revert with the bytes of a reply. -/
def bubble {α : Type} (data : List Nat) : Tx α := fun _ _ => .reverts (replyBytes data)

/-- Return the bytes of a reply. -/
def relay (data : List Nat) : Tx (List Nat) := fun _ s => output (replyBytes data) s

/-- Go on after a call that succeeded. A failed one reverts with its data. -/
def succeed (r : Bool × List Nat) : Tx Unit := if r.1 then pure () else bubble r.2

/-- The address of a new contract. A creation that failed reverts with its
    data. -/
def installed (r : Nat × List Nat) : Tx Nat := if r.1 = 0 then bubble r.2 else pure r.1

theorem replyBytes_eq {data : List Nat} (small : data.length < W) (bytes : ∀ b ∈ data, b < 256) :
    replyBytes data = data := by
  unfold replyBytes
  rw [Nat.mod_eq_of_lt small,List.take_length]
  exact (List.map_congr_left fun b h => Nat.mod_eq_of_lt (bytes b h)).trans (List.map_id _)

/-! ### Read-only methods that ask other accounts

`View` cannot ask anything. `Query` can, but no question whose answer could
bring a new state, and it has no way to write. -/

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
