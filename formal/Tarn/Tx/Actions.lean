/- Statement definitions for ordered actions and read-only methods. -/
import Tarn.Tx.Run
import Tarn.Tx.ImageDef
import Tarn.Surface.Forward

namespace Tarn.Tx
open Surface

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

def readSlot (key : Nat) : Tx U256 := fun _ s =>
  .pure ⟨s.slot key % W, Nat.mod_lt _ (by decide)⟩ s

def mappingSlot (keys : List Nat) (base : Nat) : Tx Nat := fun cd s =>
  .pure (keys.foldl (fun acc key => hashPair cd key acc) base) s

def selector (x : Nat) : Tx Nat := pure (wshr 224 x)
def logWord (topics : List Nat) (word : U256) : Tx Unit :=
  emit ⟨topics, bytesOf 32 (word.val % W)⟩

def logWords (topics data : List Nat) : Tx Unit := emit ⟨topics, wordsBytes data⟩

/-- One log of these bytes. -/
def logBytes (topics bs : List Nat) : Tx Unit := emit ⟨topics, bs⟩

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

/-- Go on where `b` holds, and revert with no data where it does not. -/
def View.need (b : Bool) : View Unit := if b then pure () else throw []

/-- What the ABI decoder asks of one array element. -/
class Element (α : Type) where
  read : Nat → View α

instance : Element U256 := ⟨View.argument⟩
instance : Element Bytes32 := ⟨fun off => View.argument off >>= fun x => pure ⟨x.val,x.bound⟩⟩
instance : Element Address := ⟨fun off => liftM (Core.callWord off : Surface.Pure Nat) >>= fun x =>
  View.need (decide (x ≤ 2^160-1)) >>= fun _ => pure (Address.ofWord x)⟩

/-- Element `i` of a calldata array. An index past the end reverts with
    empty data, where Solidity gives Panic(0x32). -/
def _root_.Tarn.CallArray.item {α : Type} [Element α] (xs : CallArray α) (i : Nat) : View α :=
  View.need (decide (i < xs.len)) >>= fun _ => Element.read (wadd xs.off (wmul 32 i))

/-- KECCAK256 of some bytes. -/
def hashBytes (bs : List Nat) : View Nat := fun cd _ => .ok (cd.chain.hash bs % W)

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

end Tarn.Tx
