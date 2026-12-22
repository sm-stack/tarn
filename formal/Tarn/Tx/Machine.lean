/- Gasless bytecode semantics. Reuse Tarn's decoder and stateless machine
   for ordinary instructions and closed STATICCALLs. Unknown instructions
   and stuck executions give no evidence, even for a halt.

   Every rule here has a proved step in the EthLib bridge, and the bridge
   covers every tree that a run can have. Nothing else has a rule, so
   SLOTNUM is stuck, and so is what the stock decoder omits but STOP:
   SIGNEXTEND, CODESIZE, PC, MSIZE and INVALID. STOP is the byte 0x00 in
   the code. A run that goes past the last byte is stuck. -/
import Tarn.Tx.Run
import Tarn.Evm

namespace Tarn.Tx

structure State extends Machine where
  own : Own
  ret : List Nat := []

inductive Boundary where
  | done (r : Run)
  | ask (q : Question) (s : Own) (resume : q.Answer → State)

inductive Action where
  | next (m : State)
  | exit (b : Boundary)
  | invoke (input : Call) (target : List Nat) (resume : Outcome → State)
  | stuck

inductive Op where
  | base (i : Instr)
  | stop
  | origin | gasprice | blockhash | coinbase | timestamp | number
  | prevrandao | gaslimit | chainid | selfbalance | basefee | blobbasefee
  | address | retSize | retCopy | caller | sload | sstore | tload | tstore | gas
  | call | callcode | delegate | balance | codeSize | codeHash
  | blobhash | selfdestruct | create | create2
  | log (topics : Nat)

def extension : List Nat → Option Op
  | 0x00 :: _ => some .stop
  | 0x30 :: _ => some .address
  | 0x31 :: _ => some .balance
  | 0x32 :: _ => some .origin
  | 0x33 :: _ => some .caller
  | 0x3a :: _ => some .gasprice
  | 0x3b :: _ => some .codeSize
  | 0x3d :: _ => some .retSize
  | 0x3e :: _ => some .retCopy
  | 0x3f :: _ => some .codeHash
  | 0x40 :: _ => some .blockhash
  | 0x41 :: _ => some .coinbase
  | 0x42 :: _ => some .timestamp
  | 0x43 :: _ => some .number
  | 0x44 :: _ => some .prevrandao
  | 0x45 :: _ => some .gaslimit
  | 0x46 :: _ => some .chainid
  | 0x47 :: _ => some .selfbalance
  | 0x48 :: _ => some .basefee
  | 0x49 :: _ => some .blobhash
  | 0x4a :: _ => some .blobbasefee
  | 0x54 :: _ => some .sload
  | 0x55 :: _ => some .sstore
  | 0x5a :: _ => some .gas
  | 0x5c :: _ => some .tload
  | 0x5d :: _ => some .tstore
  | 0xf0 :: _ => some .create
  | 0xf1 :: _ => some .call
  | 0xf2 :: _ => some .callcode
  | 0xf4 :: _ => some .delegate
  | 0xf5 :: _ => some .create2
  | 0xff :: _ => some .selfdestruct
  | op :: _ =>
    if 0xa0 ≤ op ∧ op ≤ 0xa4 then some (.log (op - 0xa0)) else none
  | [] => none

-- Give stock decoding precedence, including all PUSH widths.
def decodeAt (bytes : List Nat) (pc : Nat) : Option (Op × Nat) :=
  match decode bytes with
  | some (i, len) => some (.base i, pc + len)
  | none => (extension bytes).map fun op => (op, pc+1)

def fetch (code : List Nat) (pc : Nat) := decodeAt (drop pc code) pc

def ofOutcome (s : Own) : Outcome → Run
  | .returns out => .pure out s
  | .raw d => .raw d s
  | .reverts d => .reverts d

def returned : Outcome → List Nat
  | .returns ws => wordsBytes ws
  | .raw d | .reverts d => d

def liftStep (s : Own) (ret : List Nat) : Step → Action
  | .next m => .next ⟨m, s, ret⟩
  | .done out => .exit (.done (ofOutcome s out))
  | .invoke input target f => .invoke input target fun r => ⟨f r, s, returned r⟩
  | .fail => .stuck

def isOpen (cd : TxCall) (addr : Nat) : Bool :=
  (Precompile.ofAddr addr).isNone && (cd.chain.codeAt addr).isEmpty

def resume (pc : Nat) (stack : List Nat) (mem : Nat → Nat) (off len : Nat)
    (own : Own) (ok : Bool) (data : List Nat) : State :=
  ⟨⟨pc, (if ok then 1 else 0) :: stack, copyBytes data off len mem⟩, own, data⟩

/-- Where the frame goes on after a call that may change its account. A
    failed one leaves the account as it was when the frame asked. -/
def replied (pc : Nat) (stack : List Nat) (mem : Nat → Nat) (off len : Nat)
    (own : Own) : Reply → State
  | .failed d => resume pc stack mem off len own false d
  | .ok d store added => resume pc stack mem off len (own.afterCall store added) true d

/-- Where the frame goes on after a creation. The address is on the stack
    and the return buffer is empty, or zero is and the buffer has what the
    initcode reverted with. A creation that never started one, for want of
    balance, of depth or of a nonce, or at an address in use, failed with no
    data. The nonce of the account is not part of its `Store`. -/
def created (pc : Nat) (stack : List Nat) (mem : Nat → Nat) (own : Own) : Created → State
  | .failed d => ⟨⟨pc, 0 :: stack, mem⟩, own, d⟩
  | .ok a store added => ⟨⟨pc, a % 2^160 :: stack, mem⟩, own.afterCall store added, []⟩

/-- The longest initcode (EIP-3860). A longer one halts the frame. -/
def initLimit : Nat := 49152

def protect (cd : TxCall) (m : State) : Action :=
  if cd.static then .exit (.done .halts) else .next m

-- Stock execI consumes precompile output immediately. Also retain the
-- entire byte string, even when the destination window is shorter.
def baseRet (cd : TxCall) (m : State) (i : Instr) : List Nat :=
  match i, m.stack with
  | .staticcall, _ :: addr :: off :: len :: _ =>
    match Precompile.ofAddr addr with
    | some p => (cd.chain.precompile p (bytesAt m.mem off len)).getD []
    | none => []
  | _, _ => m.ret

/-- Two stock rules depend on values and are cut here.

    STATICCALL: a gas operand of `W - 1` is a closed call and nothing
    else, so an open target is stuck. Any other gas is always a question,
    even at a precompile or a satellite, since the callee may run out.

    EXTCODECOPY: stock reads `codeAt` as of the frame's start. Code there
    stays. An account that has none in `codeAt` can get some during an open
    call, so its code is a question. Bytes past its end are zero. -/
def baseStep (cd : TxCall) (code : List Nat) (m : State) (pc : Nat) (i : Instr) : Action :=
  let result := execI cd.toCall code i pc m.toMachine
  match i, m.stack with
  | .staticcall, gas :: addr :: off :: len :: o :: l :: st =>
    if gas = W - 1 then
      if isOpen cd addr then .stuck else liftStep m.own (baseRet cd m i) result
    else if addr < 2^160 then
      .exit (.ask (.static addr gas (bytesAt m.mem off len)) m.own fun a =>
        resume pc st m.mem o l m.own a.1 a.2)
    else .stuck
  | .extcodecopy, addr :: dst :: off :: len :: st =>
    if (cd.chain.codeAt (addr % 2^160)).isEmpty then
      .exit (.ask (.code (addr % 2^160)) m.own fun bs =>
        ⟨⟨pc, st, copyCode bs off dst len m.mem⟩, m.own, m.ret⟩)
    else liftStep m.own (baseRet cd m i) result
  | _, _ => liftStep m.own (baseRet cd m i) result

def execute (cd : TxCall) (code : List Nat) (m : State) (pc : Nat) (op : Op) : Action :=
  let s := m.own
  let mem := m.mem
  match op, m.stack with
  | .stop, _ => .exit (.done (.pure [] s))
  | .address, st => .next ⟨⟨pc, cd.self % 2^160 :: st, mem⟩, s, m.ret⟩
  | .origin, st => .next ⟨⟨pc, cd.blockCtx.origin % W :: st, mem⟩, s, m.ret⟩
  | .gasprice, st => .next ⟨⟨pc, cd.blockCtx.gasprice % W :: st, mem⟩, s, m.ret⟩
  | .blockhash, n :: st => .next ⟨⟨pc, cd.blockCtx.blockhash n % W :: st, mem⟩, s, m.ret⟩
  | .coinbase, st => .next ⟨⟨pc, cd.blockCtx.coinbase % W :: st, mem⟩, s, m.ret⟩
  | .timestamp, st => .next ⟨⟨pc, cd.blockCtx.timestamp % W :: st, mem⟩, s, m.ret⟩
  | .number, st => .next ⟨⟨pc, cd.blockCtx.number % W :: st, mem⟩, s, m.ret⟩
  | .prevrandao, st => .next ⟨⟨pc, cd.blockCtx.prevrandao % W :: st, mem⟩, s, m.ret⟩
  | .gaslimit, st => .next ⟨⟨pc, cd.blockCtx.gaslimit % W :: st, mem⟩, s, m.ret⟩
  | .chainid, st => .next ⟨⟨pc, cd.blockCtx.chainid % W :: st, mem⟩, s, m.ret⟩
  | .selfbalance, st => .next ⟨⟨pc, s.store.balance % W :: st, mem⟩, s, m.ret⟩
  | .basefee, st => .next ⟨⟨pc, cd.blockCtx.basefee % W :: st, mem⟩, s, m.ret⟩
  | .blobbasefee, st => .next ⟨⟨pc, cd.blockCtx.blobbasefee % W :: st, mem⟩, s, m.ret⟩
  | .retSize, st => .next ⟨⟨pc, m.ret.length % W :: st, mem⟩, s, m.ret⟩
  | .retCopy, dst :: off :: len :: st =>
    if off + len ≤ m.ret.length then
      .next ⟨⟨pc, st, copyBytes (m.ret.drop off) dst len mem⟩, s, m.ret⟩
    else .exit (.done .halts)
  | .caller, st => .next ⟨⟨pc, cd.sender % 2^160 :: st, mem⟩, s, m.ret⟩
  | .sload, k :: st => .next ⟨⟨pc, s.slot k % W :: st, mem⟩, s, m.ret⟩
  | .tload, k :: st => .next ⟨⟨pc, s.temp k % W :: st, mem⟩, s, m.ret⟩
  | .sstore, k :: v :: st => protect cd ⟨⟨pc, st, mem⟩, s.sstore k v, m.ret⟩
  | .tstore, k :: v :: st => protect cd ⟨⟨pc, st, mem⟩, s.tstore k v, m.ret⟩
  | .log n, off :: len :: st =>
    match splitN n st with
    | some (ts, rest) => protect cd ⟨⟨pc, rest, mem⟩, s.emit ⟨ts, bytesAt mem off len⟩, m.ret⟩
    | none => .stuck
  | .gas, st => .exit (.ask .gas s fun g => ⟨⟨pc, g % W :: st, mem⟩, s, m.ret⟩)
  | .call, gas :: addr :: v :: i :: n :: o :: l :: st =>
    if 2^160 ≤ addr then .stuck else
    if cd.static && v > 0 then .exit (.done .halts) else
    .exit (.ask (.call addr v gas (bytesAt mem i n)) s (replied pc st mem o l s))
  | .callcode, gas :: addr :: v :: i :: n :: o :: l :: st =>
    if 2^160 ≤ addr then .stuck else
    .exit (.ask (.callcode addr v gas (bytesAt mem i n)) s (replied pc st mem o l s))
  | .delegate, gas :: addr :: i :: n :: o :: l :: st =>
    if 2^160 ≤ addr then .stuck else
    .exit (.ask (.delegate addr gas (bytesAt mem i n)) s (replied pc st mem o l s))
  | .create, v :: off :: len :: st =>
    if (cd.static || decide (initLimit < len)) = true then .exit (.done .halts) else
    .exit (.ask (.create v none (bytesAt mem off len)) s (created pc st mem s))
  | .create2, v :: off :: len :: salt :: st =>
    if (cd.static || decide (initLimit < len)) = true then .exit (.done .halts) else
    .exit (.ask (.create v (some salt) (bytesAt mem off len)) s (created pc st mem s))
  | .balance, a :: st =>
    .exit (.ask (.balance (a % 2^160)) s fun n => ⟨⟨pc, n % W :: st, mem⟩, s, m.ret⟩)
  | .codeSize, a :: st =>
    .exit (.ask (.codeSize (a % 2^160)) s fun n => ⟨⟨pc, n % W :: st, mem⟩, s, m.ret⟩)
  | .codeHash, a :: st =>
    .exit (.ask (.codeHash (a % 2^160)) s fun n => ⟨⟨pc, n % W :: st, mem⟩, s, m.ret⟩)
  | .blobhash, i :: st => .next ⟨⟨pc, cd.blockCtx.blobhash i % W :: st, mem⟩, s, m.ret⟩
  | .selfdestruct, to :: _ =>
    if cd.static then .exit (.done .halts) else .exit (.done (.destroys (to % 2^160) s))
  | .base i, _ => baseStep cd code m pc i
  | _, _ => .stuck

def step (cd : TxCall) (code : List Nat) (m : State) : Action :=
  match fetch code m.pc with
  | some (op, pc) => execute cd code m pc op
  | none => .stuck

def segment (cd : TxCall) (code : List Nat) : Nat → State → Option Boundary
  | 0, _ => none
  | fuel+1, m =>
    match step cd code m with
    | .next m' => segment cd code fuel m'
    | .invoke input target k =>
      match exec input target fuel ⟨0, [], fun _ => 0⟩ with
      | some out => segment cd code fuel (k out)
      | none => none
    | .exit b => some b
    | .stuck => none

/-- A separate finite segment at every node, including *inside* the
    quantifier over answers. No uniform bound on all subtrees. -/
def From (cd : TxCall) (code : List Nat) (m : State) (r : Run) : Prop :=
  match r with
    | .ask q s f => ∃ fuel k, segment cd code fuel m = some (.ask q s k) ∧
        ∀ a, From cd code (k a) (f a)
    | .pure a s => ∃ fuel, segment cd code fuel m = some (.done (.pure a s))
    | .raw d s => ∃ fuel, segment cd code fuel m = some (.done (.raw d s))
    | .reverts d => ∃ fuel, segment cd code fuel m = some (.done (.reverts d))
    | .halts => ∃ fuel, segment cd code fuel m = some (.done .halts)
    | .destroys to s => ∃ fuel, segment cd code fuel m = some (.done (.destroys to s))
  termination_by structural r

def Runs (cd : TxCall) (pre : Own) (code : List Nat) (r : Run) : Prop :=
  From cd code ⟨⟨0, [], fun _ => 0⟩, pre, []⟩ r

theorem onward {cd code m m' r}
    (h : step cd code m = .next m') (tail : From cd code m' r) :
    From cd code m r := by
  cases r <;> rw [From] at tail ⊢ <;> obtain ⟨fuel, hf⟩ := tail <;>
    exact ⟨fuel+1, by simp only [segment, h]; exact hf⟩

end Tarn.Tx
