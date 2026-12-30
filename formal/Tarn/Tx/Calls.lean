/- Statement definitions for questions about other accounts: calls of unknown
   code, creations, SELFDESTRUCT and what is read of a reply.

   `Run` has `call` and `static`. A reply is a status and the bytes that came
   back. The address is cut to 160 bits, as the EVM does. -/
import Tarn.Tx.ImageDef

namespace Tarn.Tx
open Surface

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

/-- The zeros that fill `n` bytes up to whole words. -/
protected def padding (n : Nat) : List Nat := List.replicate ((32 - n % 32) % 32) 0

/-- A selector and words, then `len` bytes of the calldata and zeros up to
    whole words. -/
protected def packed (sel : Nat) (words : List Nat) (off len : Nat) : Tx (List Nat) := fun cd s =>
  .pure (callData sel words ++ bytesAt cd.data off len ++ Tx.padding len) s

/-- The input of a typed call whose last argument is `bytes`: `args` are the
    argument words before it. Zeros fill the bytes up, whatever does in the
    calldata. A length of 2^64 or more reverts, as in Solidity. -/
protected def forward (sel : Nat) (args : List Nat) (b : CallBytes) : Tx (List Nat) := do
  Core.req (decide (b.len < 2^64)) []
  Tx.packed sel (args ++ [32 * (args.length + 1), b.len]) b.off b.len

/-- All the calldata, to pass on. -/
def calldata : Tx (List Nat) := fun cd s => .pure (bytesAt cd.data 0 (cd.size % W)) s

/-- The bytes of a reply that RETURNDATASIZE counts. For a reply that a
    chain can give these are all of it (`replyBytes_eq` in Open). -/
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

/-- Return these bytes. -/
def returnBytes (bs : List Nat) : Tx (List Nat) := fun _ s => output bs s

/-- An argument as the ABI lays it out: a word of the head, or bytes after the
    head, for which the head has the place. -/
inductive Arg where
  | word (x : Nat)
  | tail (bs : List Nat)

/-- The words of the head, where the next tail starts at `next`. -/
def Arg.head : List Arg → Nat → List Nat
  | [], _ => []
  | .word x :: as, next => x :: head as next
  | .tail bs :: as, next => next :: head as (next + bs.length)

def Arg.tails : List Arg → List Nat
  | [] => []
  | .word _ :: as => tails as
  | .tail bs :: as => bs ++ tails as

/-- Solidity's `abi.encode`. -/
def encoded (as : List Arg) : List Nat := wordsBytes (Arg.head as (32 * as.length)) ++ Arg.tails as

/-- The tail of a `bytes`, and of an array of words. -/
def Arg.ofBytes (bs : List Nat) : Arg := .tail (wordsBytes [bs.length] ++ bs ++ Tx.padding bs.length)
def Arg.ofWords (ws : List Nat) : Arg := .tail (wordsBytes (ws.length :: ws))

/-- A struct with a member that has a tail. It is laid out as arguments are,
    and its places count from its own start. A struct of words has no tail: its
    members are words of the head that it is in. -/
def Arg.ofStruct (members : List Arg) : Arg := .tail (encoded members)

/-- An array of `n` elements without tails, which are the bytes `bs`. -/
def Arg.ofItems (n : Nat) (bs : List Nat) : Arg := .tail (wordsBytes [n] ++ bs)

/-- An array of `n` elements that have tails each. Their places count from
    behind the length. -/
def Arg.ofArray (n : Nat) (items : List Arg) : Arg := .tail (wordsBytes [n] ++ encoded items)

/-- Go on after a call that succeeded. A failed one reverts with its data. -/
def succeed (r : Bool × List Nat) : Tx Unit := if r.1 then pure () else bubble r.2

/-- The address of a new contract. A creation that failed reverts with its
    data. -/
def installed (r : Nat × List Nat) : Tx Nat := if r.1 = 0 then bubble r.2 else pure r.1

/-- Go on with the reply of a call that succeeded or of one that failed. As
    Solidity's `try`, but nothing is checked or decoded: a call of an account
    without code succeeds with no data, where Solidity may revert, and a reply
    too short for what `ok` reads never goes to `fail`. What `ok` itself
    reverts with is not caught, as in Solidity. -/
def tryCall {α : Type} (x : Tx (Bool × List Nat)) (ok fail : List Nat → Tx α) : Tx α :=
  x >>= fun r => if r.1 then ok r.2 else fail r.2

/-- Go on with the address of a new contract, or with what the initcode
    reverted with. That is no data too where the creation never started. -/
def tryCreate {α : Type} (x : Tx (Nat × List Nat)) (ok : Nat → Tx α) (fail : List Nat → Tx α) : Tx α :=
  x >>= fun r => if r.1 = 0 then fail r.2 else ok r.1

end Tarn.Tx
