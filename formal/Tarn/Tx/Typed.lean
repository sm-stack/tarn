/- Typed words, calldata views and constructor arguments for stateful entries. -/
import Tarn.Tx.Query
import Tarn.Tx.Encode
import Tarn.Surface.Types
import Tarn.Proof.WordBounds

namespace Tarn.Tx
open Kernel Surface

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

def logWord (topics : List Nat) (word : U256) : Tx Unit :=
  emit ⟨topics, bytesOf 32 (word.val % W)⟩

def View.readSlot (key : Nat) : View U256 := fun _ s =>
  .ok ⟨s.slot key % W, Nat.mod_lt _ (by decide)⟩

def View.argument (off : Nat) : View U256 := fun cd _ =>
  .ok ⟨cd.toCall off, cd.toCall.word_lt off⟩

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

/-- Word `i` of a frame's own bytes past its code. Past their end it reads
    zeros, as CODECOPY does. -/
def codeArg (args : List Nat) (i : Nat) : Tx U256 := fun _ s =>
  .pure ⟨wordAt args i,loadWord_lt _ _⟩ s

/-- Word `i` of the `n` immutable words. -/
def View.immutable (n i : Nat) : View U256 := fun cd _ =>
  .ok ⟨wordAt (ownData n cd) i,Kernel.loadWord_lt _ _⟩

def immutable (n i : Nat) : Tx U256 := (View.immutable n i).toTx

/-! What `tx_constructor` makes an entry of: it refuses value and reads the
arguments in order, each with the test that its type asks for. -/
namespace Constructor

abbrev Entry := Tx (List Nat)

def unpaid (k : Entry) : Entry :=
  Core.callValue >>= fun v => Core.req (decide (v = 0)) [] >>= fun _ => k

def word (args : List Nat) (i : Nat) (k : U256 → Entry) : Entry := codeArg args i >>= k

def addr (args : List Nat) (i : Nat) (k : Address → Entry) : Entry :=
  codeArg args i >>= fun w => Core.req (decide (w.val ≤ 2^160-1)) [] >>= fun _ =>
    k (Address.ofWord w.val)

def flag (args : List Nat) (i : Nat) (k : Bool → Entry) : Entry :=
  codeArg args i >>= fun w => Core.req (decide (w.val ≤ 1)) [] >>= fun _ =>
    k (decide (w.val = 1))

end Constructor

theorem codeWord_lt (bs : List Nat) (off i : Nat) : codeWord bs off i < W := Kernel.loadWord_lt _ _

/-- One EXTCODECOPY of `n` words of an account's code, from byte `off` on.
    The result gives word `i` of them, and zero past the last. -/
def codeWords (addr off n : Nat) : Tx (Nat → U256) := fun cd s =>
  withCode cd addr s fun bs => .pure (fun i => if i < n then ⟨codeWord bs off i,codeWord_lt _ _ _⟩ else 0) s

/-- A byte of an argument of type `bytes`. It is no `Element`, so `item`
    does not read one. -/
protected def Byte := Fp 256

/-- An argument of type `bytes`: where its bytes start in the calldata, and
    how many there are. -/
abbrev CallBytes := CallArray Tx.Byte

/-- The bytes of an argument. A length of 2^64 or more reverts, as in
    Solidity. -/
def _root_.Tarn.CallArray.bytes (b : CallBytes) : View (List Nat) :=
  View.need (decide (b.len < 2^64)) >>= fun _ cd _ => .ok (bytesAt cd.data b.off b.len)

/-- `n` bytes of an argument from byte `i` on. Past its end it reverts. -/
def _root_.Tarn.CallArray.slice (b : CallBytes) (i n : Nat) : View CallBytes :=
  View.need (decide (i ≤ b.len)) >>= fun _ =>
  View.need (decide (n ≤ wsub b.len i)) >>= fun _ => pure ⟨wadd b.off i, n⟩

/-- The word at byte `i` of an argument. -/
def _root_.Tarn.CallArray.wordAt (b : CallBytes) (i : Nat) : View U256 :=
  b.slice i 32 >>= fun w => View.argument w.off

/-- The input of a typed call whose last argument is `bytes`: `args` are the
    argument words before it. Zeros fill the bytes up, whatever does in the
    calldata. A length of 2^64 or more reverts, as in Solidity. -/
protected def forward (sel : Nat) (args : List Nat) (b : CallBytes) : Tx (List Nat) := do
  Core.req (decide (b.len < 2^64)) []
  Tx.packed sel (args ++ [32 * (args.length + 1), b.len]) b.off b.len

theorem replyAt_lt (data : List Nat) (off : Nat) : replyAt data off < W := Kernel.loadWord_lt _ _

/-- RETURNDATACOPY of one word. Past the end of the reply it halts, so
    check `replySize` first to revert instead. -/
def replyWord (data : List Nat) (off : Nat) : Tx U256 := fun _ s =>
  if off + 32 ≤ data.length then .pure ⟨replyAt data off, replyAt_lt _ _⟩ s else .halts

def Query.codeWords (addr off n : Nat) : Query (Nat → U256) := fun cd _ =>
  let words bs := .ok fun i => if i < n then ⟨codeWord bs off i,codeWord_lt _ _ _⟩ else 0
  if (cd.chain.codeAt (addr % 2^160)).isEmpty then .ask (.code (addr % 2^160)) rfl words
  else words (cd.chain.codeAt (addr % 2^160))

def Query.replyWord (data : List Nat) (off : Nat) : Query U256 := fun _ _ =>
  if off + 32 ≤ data.length then .ok ⟨replyAt data off, replyAt_lt _ _⟩ else .halts

end Tarn.Tx
