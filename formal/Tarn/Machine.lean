/- The EVM as one machine: what an account's code does when it is called,
   as a tree of what the frame asks of its environment (`Run`).

   Every compiler theorem is stated with it (`Runs`), stateful or not, so it
   is trusted. A pure function's outcome is the tree `ended`. It uses the
   words of Lang and Plain and the trees of Tree, and nothing of Evm.lean,
   the stock machine that the checker is proved against: Proof/Machine takes
   those runs over. Test/MachineTest runs lines that revm runs.

   Where the model does not follow the EVM it is stuck, and a stuck run
   gives no evidence, not even of a halt:
   - an opcode without a rule: CODESIZE, PC, MSIZE, INVALID and SLOTNUM;
   - a PUSH cut off by the end of the code, and a step past the last byte;
   - a stack too short, and a jump to no JUMPDEST;
   - an address of 2^160 or more in STATICCALL, CALL, CALLCODE and
     DELEGATECALL. The EVM cuts it to 160 bits, and so do BALANCE,
     EXTCODESIZE, EXTCODECOPY, EXTCODEHASH and SELFDESTRUCT here, which
     only name an account. A call's operand picks the code that runs and
     stands in the question as it is, so code has to cut it before.

   `codeAt a = []` means that the chain does not know the code of `a`. It
   says nothing of that account, and not that it has none.

   `Runs` says what the code does when it has the means to finish:
   - gas is absent. A closed call, which passes `W - 1`, is answered as if
     its callee had enough to finish, though the EVM passes on 63/64 of
     what is left. A callee that runs out is outside the model;
   - the limit of 1024 on the depth of calls is absent. The EVM fails a
     call past it, and a closed call there is outside the model. An open
     call may be answered as failed, so nothing is missing there;
   - the limit of 1024 stack items is absent.

   Every stack item is meant below 2^256, as each rule leaves it (`step_words`
   in Proof/Machine). Memory is a byte at each offset, 0 where nothing was
   written. The hash and the precompiles are the chain's (`Chain`),
   functions nothing is assumed of. -/
import Tarn.Lang
import Tarn.Plain
import Tarn.Tx.Tree

namespace Tarn.EVM
open Tx

/-! ### Instructions and code -/

inductive Instr where
  | stop
  | add | mul | sub | div | sdiv | mod | smod | addmod | mulmod | exp | signextend
  | lt | gt | slt | sgt | eq | iszero | and | or | xor | not | byte | shl | shr | sar | clz
  | keccak
  | address | balance | origin | caller | callvalue | cdload | cdsize | cdcopy | codecopy
  | gasprice | extcodesize | extcodecopy | retsize | retcopy | extcodehash
  | blockhash | coinbase | timestamp | number | prevrandao | gaslimit | chainid
  | selfbalance | basefee | blobhash | blobbasefee
  | pop | mload | mstore | mstore8 | sload | sstore | jump | jumpi | gas | jumpdest
  | tload | tstore | mcopy
  | push (v : Nat)
  /-- `dup 1` is DUP1, which copies the top. -/
  | dup (j : Nat)
  | swap (j : Nat)
  | log (topics : Nat)
  | create | call | callcode | ret | delegatecall | create2 | staticcall | revert | selfdestruct
  deriving DecidableEq

/-- The instruction of each opcode but the PUSHes. -/
def opcode : Nat → Option Instr
  | 0x00 => some .stop
  | 0x01 => some .add
  | 0x02 => some .mul
  | 0x03 => some .sub
  | 0x04 => some .div
  | 0x05 => some .sdiv
  | 0x06 => some .mod
  | 0x07 => some .smod
  | 0x08 => some .addmod
  | 0x09 => some .mulmod
  | 0x0a => some .exp
  | 0x0b => some .signextend
  | 0x10 => some .lt
  | 0x11 => some .gt
  | 0x12 => some .slt
  | 0x13 => some .sgt
  | 0x14 => some .eq
  | 0x15 => some .iszero
  | 0x16 => some .and
  | 0x17 => some .or
  | 0x18 => some .xor
  | 0x19 => some .not
  | 0x1a => some .byte
  | 0x1b => some .shl
  | 0x1c => some .shr
  | 0x1d => some .sar
  | 0x1e => some .clz
  | 0x20 => some .keccak
  | 0x30 => some .address
  | 0x31 => some .balance
  | 0x32 => some .origin
  | 0x33 => some .caller
  | 0x34 => some .callvalue
  | 0x35 => some .cdload
  | 0x36 => some .cdsize
  | 0x37 => some .cdcopy
  | 0x39 => some .codecopy
  | 0x3a => some .gasprice
  | 0x3b => some .extcodesize
  | 0x3c => some .extcodecopy
  | 0x3d => some .retsize
  | 0x3e => some .retcopy
  | 0x3f => some .extcodehash
  | 0x40 => some .blockhash
  | 0x41 => some .coinbase
  | 0x42 => some .timestamp
  | 0x43 => some .number
  | 0x44 => some .prevrandao
  | 0x45 => some .gaslimit
  | 0x46 => some .chainid
  | 0x47 => some .selfbalance
  | 0x48 => some .basefee
  | 0x49 => some .blobhash
  | 0x4a => some .blobbasefee
  | 0x50 => some .pop
  | 0x51 => some .mload
  | 0x52 => some .mstore
  | 0x53 => some .mstore8
  | 0x54 => some .sload
  | 0x55 => some .sstore
  | 0x56 => some .jump
  | 0x57 => some .jumpi
  | 0x5a => some .gas
  | 0x5b => some .jumpdest
  | 0x5c => some .tload
  | 0x5d => some .tstore
  | 0x5e => some .mcopy
  | 0xf0 => some .create
  | 0xf1 => some .call
  | 0xf2 => some .callcode
  | 0xf3 => some .ret
  | 0xf4 => some .delegatecall
  | 0xf5 => some .create2
  | 0xfa => some .staticcall
  | 0xfd => some .revert
  | 0xff => some .selfdestruct
  | op =>
    if 0x80 ≤ op ∧ op ≤ 0x8f then some (.dup (op - 0x7f))
    else if 0x90 ≤ op ∧ op ≤ 0x9f then some (.swap (op - 0x8f))
    else if 0xa0 ≤ op ∧ op ≤ 0xa4 then some (.log (op - 0xa0))
    else none

/-- PUSH0 to PUSH32. -/
def isPush (op : Nat) : Bool := decide (0x5f ≤ op ∧ op ≤ 0x7f)

/-- How many bytes of data follow an opcode. -/
def dataLen (op : Nat) : Nat := if isPush op then op - 0x5f else 0

/-- The instruction at the front of the bytes, and how many bytes it takes. -/
def decode : List Nat → Option (Instr × Nat)
  | [] => none
  | op :: rest =>
    if isPush op then
      let data := rest.take (dataLen op)
      if data.length = dataLen op ∧ data.all (· < 256) = true then
        some (.push (beNat data 0), dataLen op + 1)
      else none
    else (opcode op).map (·, 1)

/-- The instruction at `pc` and the place of the one after it. -/
def fetch (code : List Nat) (pc : Nat) : Option (Instr × Nat) :=
  (decode (code.drop pc)).map fun (i, len) => (i, pc + len)

/-- Is byte `d` a JUMPDEST? The code is read from its start, and the first
    `skip` bytes are data of a PUSH, which cannot be one. -/
def isDest : (code : List Nat) → (d : Nat) → (skip : Nat := 0) → Bool
  | [], _, _ => false
  | op :: _, 0, skip => skip == 0 && op == 0x5b
  | op :: rest, d + 1, 0 => isDest rest d (dataLen op)
  | _ :: rest, d + 1, skip + 1 => isDest rest d skip

/-! ### Words and memory

The other words are those of Plain, and of Lang where they are signed. -/

/-- SIGNEXTEND: `x` read as a signed number of `b + 1` bytes. Bit `8 * b + 7`
    is its sign, and every bit above becomes that bit. From byte 31 on there
    is none above. -/
def signextendW (b x : Nat) : Nat :=
  if b < 31 then
    let low := x % 2 ^ (8 * b + 8)
    if 2 ^ (8 * b + 7) ≤ low then W - 2 ^ (8 * b + 8) + low else low
  else x % W

/-- Memory with `len` bytes from `dest` on replaced by those of `src`. -/
def write (mem : Nat → Nat) (dest len : Nat) (src : Nat → Nat) : Nat → Nat :=
  fun k => if dest ≤ k ∧ k < dest + len then src (k - dest) else mem k

/-- The bytes of a list from `off` on, and zeros past its end. -/
def bytesFrom (bs : List Nat) (off : Nat) : Nat → Nat := fun i => bs.getD (off + i) 0 % 256

/-- Bytes that a call returned. No more are written than there are. -/
def writeReply (mem : Nat → Nat) (dest len : Nat) (data : List Nat) : Nat → Nat :=
  write mem dest (min len data.length) (bytesFrom data 0)

/-! ### A frame -/

structure State where
  pc : Nat
  stack : List Nat
  /-- The byte at each offset of memory. -/
  mem : Nat → Nat
  /-- The storage, balance and logs of the account that runs. -/
  own : Own
  /-- What the last call returned: the buffer of RETURNDATACOPY. -/
  ret : List Nat

def start (own : Own) : State := ⟨0, [], fun _ => 0, own, []⟩

/-- Where a frame stops: at its end, or at a question. -/
inductive Boundary where
  | done (r : Run)
  | ask (q : Question) (own : Own) (resume : q.Answer → State)

inductive Action where
  | next (m : State)
  | exit (b : Boundary)
  /-- A closed call: `code` runs as `cd`, and its answer resumes the frame. -/
  | invoke (cd : TxCall) (code : List Nat) (resume : Bool × List Nat → State)
  | stuck

/-- The longest initcode (EIP-3860). A longer one halts the frame. -/
def initLimit : Nat := 49152

/-- The frame of a closed call. It is static and brings no value. -/
def callee (cd : TxCall) (addr : Nat) (mem : Nat → Nat) (off len : Nat) : TxCall where
  data := fun i => if i < len then mem (off + i) % 256 else 0
  size := len
  value := 0
  chain := cd.chain
  caller := cd.self
  static := true
  self := addr
  blockCtx := cd.blockCtx

/-- Run instruction `i`, where `pc` is the place of the instruction after it.

    STATICCALL and EXTCODECOPY depend on what `Chain` knows. A gas operand
    of `W - 1` marks a closed call: the callee is a precompile or code in
    `codeAt`, and the model computes the answer. It is stuck where the
    chain knows neither. Any other gas asks the environment, even for a
    precompile, since the callee may run out. Code in `codeAt` is there for
    good. An account without any may get some during a call, so its code is
    a question. -/
def execute (cd : TxCall) (code : List Nat) (m : State) (pc : Nat) (i : Instr) : Action :=
  let s := m.own
  let mem := m.mem
  let go stack := Action.next { m with pc, stack }
  let store stack mem := Action.next { m with pc, stack, mem }
  let done r := Action.exit (.done r)
  let ask q resume := Action.exit (.ask q s resume)
  -- An instruction that a static frame may not run.
  let change stack own := if cd.static then done .halts else Action.next { m with pc, stack, own }
  -- After a call: whether it succeeded, and its data in memory and the buffer.
  let back stack off len (own : Own) (a : Bool × List Nat) : State :=
    ⟨pc, (if a.1 then 1 else 0) :: stack, writeReply mem off len a.2, own, a.2⟩
  let replied stack off len : Reply → State
    | .failed d => back stack off len s (false, d)
    | .ok d st added => back stack off len (s.afterCall st added) (true, d)
  -- After a creation: the address, or zero and what the initcode reverted
  -- with. One that never ran its initcode, for want of balance, of depth or
  -- of a nonce, or at an address in use, failed with no data. The nonce of
  -- the account is not part of its `Store`.
  let created stack : Created → State
    | .failed d => ⟨pc, 0 :: stack, mem, s, d⟩
    | .ok a st added => ⟨pc, a % 2^160 :: stack, mem, s.afterCall st added, []⟩
  match i, m.stack with
  -- Words
  | .push v, st => go (v :: st)
  | .pop, _ :: st => go st
  | .dup j, st =>
    match st[j - 1]? with
    | some v => go (v :: st)
    | none => .stuck
  | .swap j, a :: st =>
    match st[j - 1]? with
    | some b => go (b :: st.set (j - 1) a)
    | none => .stuck
  | .add, a :: b :: st => go (wadd a b :: st)
  | .mul, a :: b :: st => go (wmul a b :: st)
  | .sub, a :: b :: st => go (wsub a b :: st)
  | .div, a :: b :: st => go (wdiv a b :: st)
  | .sdiv, a :: b :: st => go (sdivW a b :: st)
  | .mod, a :: b :: st => go (wmod a b :: st)
  | .smod, a :: b :: st => go (smodW a b :: st)
  | .addmod, a :: b :: n :: st => go (waddmod a b n :: st)
  | .mulmod, a :: b :: n :: st => go (wmulmod a b n :: st)
  | .exp, a :: b :: st => go (wexp a b :: st)
  | .signextend, b :: x :: st => go (signextendW b x :: st)
  | .lt, a :: b :: st => go (wlt a b :: st)
  | .gt, a :: b :: st => go (wlt b a :: st)
  | .slt, a :: b :: st => go (sltW a b :: st)
  | .sgt, a :: b :: st => go (sltW b a :: st)
  | .eq, a :: b :: st => go (weq a b :: st)
  | .iszero, a :: st => go (wiszero a :: st)
  | .and, a :: b :: st => go (wand a b :: st)
  | .or, a :: b :: st => go (wor a b :: st)
  | .xor, a :: b :: st => go (wxor a b :: st)
  | .not, a :: st => go (wnot a :: st)
  | .byte, i :: a :: st => go (wbyte i a :: st)
  | .shl, shift :: a :: st => go (wshl shift a :: st)
  | .shr, shift :: a :: st => go (wshr shift a :: st)
  | .sar, shift :: a :: st => go (sarW shift a :: st)
  | .clz, a :: st => go (wclz a :: st)
  -- Memory, code and the call's data
  | .keccak, off :: len :: st => go (cd.chain.hash (bytesAt mem off len) % W :: st)
  | .mload, off :: st => go (loadWord mem off :: st)
  | .mstore, off :: v :: st => store st (write mem off 32 (bytesFrom (wordBytes v) 0))
  | .mstore8, off :: v :: st => store st (write mem off 1 fun _ => v % 256)
  | .mcopy, dst :: off :: len :: st => store st (write mem dst len fun i => mem (off + i))
  | .codecopy, dst :: off :: len :: st => store st (write mem dst len (bytesFrom code off))
  | .callvalue, st => go (cd.value % W :: st)
  | .cdsize, st => go (cd.size % W :: st)
  | .cdload, off :: st => go (loadWord cd.data off :: st)
  | .cdcopy, dst :: off :: len :: st => store st (write mem dst len fun i => cd.data (off + i) % 256)
  | .retsize, st => go (m.ret.length % W :: st)
  | .retcopy, dst :: off :: len :: st =>
    if off + len ≤ m.ret.length then store st (write mem dst len (bytesFrom m.ret off)) else done .halts
  -- Control
  | .jumpdest, st => go st
  | .jump, d :: st => if isDest code d then .next { m with pc := d, stack := st } else .stuck
  | .jumpi, d :: c :: st =>
    if c = 0 then go st
    else if isDest code d then .next { m with pc := d, stack := st }
    else .stuck
  -- The end of the frame. Whole words are returned as words.
  | .stop, _ => done (.pure [] s)
  | .ret, off :: len :: _ =>
    if len % 32 = 0 then done (.pure ((List.range (len / 32)).map fun i => loadWord mem (off + 32 * i)) s)
    else done (.raw (bytesAt mem off len) s)
  | .revert, off :: len :: _ => done (.reverts (bytesAt mem off len))
  | .selfdestruct, to :: _ => if cd.static then done .halts else done (.destroys (to % 2^160) s)
  -- The call, the block and the transaction
  | .address, st => go (cd.self % 2^160 :: st)
  | .caller, st => go (cd.sender :: st)
  | .origin, st => go (cd.blockCtx.origin % W :: st)
  | .gasprice, st => go (cd.blockCtx.gasprice % W :: st)
  | .blockhash, n :: st => go (cd.blockCtx.blockhash n % W :: st)
  | .coinbase, st => go (cd.blockCtx.coinbase % W :: st)
  | .timestamp, st => go (cd.blockCtx.timestamp % W :: st)
  | .number, st => go (cd.blockCtx.number % W :: st)
  | .prevrandao, st => go (cd.blockCtx.prevrandao % W :: st)
  | .gaslimit, st => go (cd.blockCtx.gaslimit % W :: st)
  | .chainid, st => go (cd.blockCtx.chainid % W :: st)
  | .basefee, st => go (cd.blockCtx.basefee % W :: st)
  | .blobhash, i :: st => go (cd.blockCtx.blobhash i % W :: st)
  | .blobbasefee, st => go (cd.blockCtx.blobbasefee % W :: st)
  -- The account
  | .selfbalance, st => go (s.store.balance % W :: st)
  | .sload, k :: st => go (s.slot k % W :: st)
  | .tload, k :: st => go (s.temp k % W :: st)
  | .sstore, k :: v :: st => change st (s.sstore k v)
  | .tstore, k :: v :: st => change st (s.tstore k v)
  | .log n, off :: len :: st =>
    if n ≤ st.length then change (st.drop n) (s.emit ⟨st.take n, bytesAt mem off len⟩) else .stuck
  -- Questions
  | .gas, st => ask .gas fun g => { m with pc, stack := g % W :: st }
  | .balance, a :: st => ask (.balance (a % 2^160)) fun n => { m with pc, stack := n % W :: st }
  | .extcodesize, a :: st => ask (.codeSize (a % 2^160)) fun n => { m with pc, stack := n % W :: st }
  | .extcodehash, a :: st => ask (.codeHash (a % 2^160)) fun n => { m with pc, stack := n % W :: st }
  | .extcodecopy, a :: dst :: off :: len :: st =>
    let copied bs := { m with pc, stack := st, mem := write mem dst len (bytesFrom bs off) }
    match cd.chain.codeAt (a % 2^160) with
    | [] => ask (.code (a % 2^160)) copied
    | known => .next (copied known)
  | .staticcall, gas :: a :: i :: n :: o :: l :: st =>
    if 2^160 ≤ a then .stuck
    else if gas ≠ W - 1 then ask (.static a gas (bytesAt mem i n)) (back st o l s)
    else match Precompile.ofAddr a with
      | some p =>
        match cd.chain.precompile p (bytesAt mem i n) with
        | some out => .next (back st o l s (true, out))
        | none => .next (back st o l s (false, []))
      | none =>
        match cd.chain.codeAt a with
        | [] => .stuck
        | known => .invoke (callee cd a mem i n) known (back st o l s)
  | .call, gas :: a :: v :: i :: n :: o :: l :: st =>
    if 2^160 ≤ a then .stuck
    else if cd.static ∧ 0 < v then done .halts
    else ask (.call a v gas (bytesAt mem i n)) (replied st o l)
  | .callcode, gas :: a :: v :: i :: n :: o :: l :: st =>
    if 2^160 ≤ a then .stuck else ask (.callcode a v gas (bytesAt mem i n)) (replied st o l)
  | .delegatecall, gas :: a :: i :: n :: o :: l :: st =>
    if 2^160 ≤ a then .stuck else ask (.delegate a gas (bytesAt mem i n)) (replied st o l)
  | .create, v :: off :: len :: st =>
    if cd.static ∨ initLimit < len then done .halts
    else ask (.create v none (bytesAt mem off len)) (created st)
  | .create2, v :: off :: len :: salt :: st =>
    if cd.static ∨ initLimit < len then done .halts
    else ask (.create v (some salt) (bytesAt mem off len)) (created st)
  | _, _ => .stuck

def step (cd : TxCall) (code : List Nat) (m : State) : Action :=
  match fetch code m.pc with
  | some (i, pc) => execute cd code m pc i
  | none => .stuck

/-! ### Closed calls

The callee takes the same `step`. What it computes has to follow from its
call and the chain alone, so it is stuck at a question and at a read of its
own account, whose state the caller's frame does not have. It cannot write:
its frame is static, a write there is a halt, and a halt is no answer. -/

/-- The three reads of the account's state. -/
def readsOwn (code : List Nat) (pc : Nat) : Bool :=
  match fetch code pc with
  | some (.sload, _) | some (.tload, _) | some (.selfbalance, _) => true
  | _ => false

/-- What the caller sees of a frame that ended. A frame that halted takes
    all of its gas along, so nothing is said of it. -/
def answer : Run → Option (Bool × List Nat)
  | .pure words _ => some (true, words.flatMap wordBytes)
  | .raw data _ => some (true, data)
  | .reverts data => some (false, data)
  | _ => none

/-- How a frame ends that does what a pure function says: with its outcome,
    and the account as it was. -/
def ended (own : Own) : Outcome → Run
  | .returns ws => .pure ws own
  | .raw d => .raw d own
  | .reverts d => .reverts d

/-- The account that a callee starts with. No answer depends on it. -/
def blank : Own := ⟨⟨fun _ => 0, fun _ => 0, 0⟩, []⟩

def closed (cd : TxCall) (code : List Nat) : Nat → State → Option (Bool × List Nat)
  | 0, _ => none
  | fuel + 1, m =>
    if readsOwn code m.pc then none
    else match step cd code m with
      | .next m' => closed cd code fuel m'
      | .invoke cd' code' resume =>
        match closed cd' code' fuel (start blank) with
        | some a => closed cd code fuel (resume a)
        | none => none
      | .exit (.done r) => answer r
      | _ => none

/-! ### Runs -/

/-- From `m` to the end of the frame or to its next question. -/
def segment (cd : TxCall) (code : List Nat) : Nat → State → Option Boundary
  | 0, _ => none
  | fuel + 1, m =>
    match step cd code m with
    | .next m' => segment cd code fuel m'
    | .invoke cd' code' resume =>
      match closed cd' code' fuel (start blank) with
      | some a => segment cd code fuel (resume a)
      | none => none
    | .exit b => some b
    | .stuck => none

/-- From `m` the code behaves as the tree says, whatever each answer is.
    Each stretch has a finite length of its own, chosen after the answer. -/
def From (cd : TxCall) (code : List Nat) (m : State) : Run → Prop
  | .ask q s f => ∃ fuel k, segment cd code fuel m = some (.ask q s k) ∧ ∀ a, From cd code (k a) (f a)
  | .pure ws s => ∃ fuel, segment cd code fuel m = some (.done (.pure ws s))
  | .raw d s => ∃ fuel, segment cd code fuel m = some (.done (.raw d s))
  | .reverts d => ∃ fuel, segment cd code fuel m = some (.done (.reverts d))
  | .halts => ∃ fuel, segment cd code fuel m = some (.done .halts)
  | .destroys to s => ∃ fuel, segment cd code fuel m = some (.done (.destroys to s))

/-- Called as `cd` with its account in state `own`, the code behaves as the
    tree says. -/
def Runs (cd : TxCall) (own : Own) (code : List Nat) (r : Run) : Prop :=
  From cd code (start own) r

end Tarn.EVM

namespace Tarn.Tx

/-- The name that Tx theorems are stated with: called as `cd` with its
    account in state `pre`, the code behaves as the tree says. -/
abbrev Runs (cd : TxCall) (pre : Own) (code : List Nat) (r : Run) : Prop := EVM.Runs cd pre code r

end Tarn.Tx
