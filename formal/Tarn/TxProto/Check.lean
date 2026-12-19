/- Reflect a bounded region of bytecode. A forward join must match the
   entire advertised Frame. A backward JUMP retains the actual frame
   for a separate loop invariant and decreasing-counter proof. -/
import Tarn.TxProto.Store

namespace Tarn.TxProto

structure Input where
  retId : Nat := 0
  mem : Mem := .empty
  off : Nat := 0
  len : Nat := 0
  deriving DecidableEq

def Input.den (e : Env) (i : Input) := bytesAt (i.mem.den e) i.off i.len

inductive Plan where
  | invalid
  | ret (s : SymStore) (out : Option Sym)
  | revert
  | error36 (a b : Nat)
  | write (rest : Plan)
  | branch (cond : Sym) (fall jump : Plan)
  | bounds (retId endOff : Nat) (rest : Plan)
  | calls (s : SymStore) (addr amount : Sym) (input : Input) (failed ok : Plan)
  | asks (s : SymStore) (addr : Sym) (input : Input) (failed ok : Plan)
  | join
  | back (frame : Frame)
  deriving DecidableEq

abbrev Tail := State → Run

def Plan.eval (next : Env → Run) (tail : Tail) (e : Env) : Plan → Run
  | .invalid => .halts -- excluded by valid
  | .ret s out => .pure (out.toList.map fun a => a.den e % W) (s.den e)
  | .revert => .reverts []
  | .error36 a b => .reverts (bytesOf 32 (a % W) ++ (bytesOf 32 (b % W)).take 4)
  | .write p => if e.cd.static then .halts else p.eval next tail e
  | .branch c f j => if c.den e = 0 then f.eval next tail e else j.eval next tail e
  | .bounds retId last p => if last ≤ (e.replies retId).length then p.eval next tail e else .halts
  | .calls s a v i f k =>
    if e.cd.static && v.den e > 0 then .halts else
    .calls ⟨a.den e % 2^160, v.den e, i.den e⟩ (s.den e) fun
      | .failed d => f.eval next tail (e.reply i.retId d)
      | .ok d st added => k.eval next tail (e.success s.gen i.retId ((s.den e).afterCall st added) d)
  | .asks s a i f k => .asks ⟨a.den e % 2^160, 0, i.den e⟩ (s.den e)
      fun b d => if b then k.eval next tail (e.reply i.retId d) else f.eval next tail (e.reply i.retId d)
  | .join => next e
  | .back f => tail (f.den e)

abbrev Plan.den := Plan.eval (fun _ => .halts)

-- These are proof obligations, never inputs to Boolean equality. Closed
-- satellite proofs remain in Tarn. Here an ASK requires an open address.
def Plan.Needs (next : Env → Prop) (code : List Nat) (tail : Tail) (e : Env) : Plan → Prop
  | .invalid => False
  | .ret .. | .revert | .error36 .. => True
  | .write p => p.Needs next code tail e
  | .branch c f j => if c.den e = 0 then f.Needs next code tail e else j.Needs next code tail e
  | .bounds _ _ p => p.Needs next code tail e
  | .calls s _ _ i f k => (∀ d, f.Needs next code tail (e.reply i.retId d)) ∧
      ∀ d st added, k.Needs next code tail (e.success s.gen i.retId ((s.den e).afterCall st added) d)
  | .asks _ a i f k => isOpen e.cd (a.den e % 2^160) = true ∧
      (∀ d, f.Needs next code tail (e.reply i.retId d)) ∧ ∀ d, k.Needs next code tail (e.reply i.retId d)
  | .join => next e
  | .back f => From e.cd code (f.den e) (tail (f.den e))

abbrev Plan.Ready := Plan.Needs (fun _ => False)

def Plan.valid : Plan → Bool
  | .invalid => false
  | .write p | .bounds _ _ p => p.valid
  | .branch _ f j | .calls _ _ _ _ f j | .asks _ _ _ f j => f.valid && j.valid
  | _ => true

-- No expression may anticipate a future reply or storage snapshot.
def inScope (s : SymStore) (retId : Nat) (st : List Sym) (m : Mem) : Bool :=
  st.all (Sym.scoped s.gen retId) && m.scoped s.gen retId && s.scoped s.gen retId

def Mem.output (m : Mem) (retId dst len : Nat) : Mem :=
  if len = 0 then m else m.copy retId dst 0 len

-- A branch on the success bit has a known successor in each continuation.
def branchOn (c : Sym) (fall jump : Plan) : Plan :=
  match c with
  | .lit n => if n = 0 then fall else jump
  | _ => .branch c fall jump

def Sym.addrOK : Sym → Bool
  | .caller | .address | .low160 _ => true
  | .lit a => decide (a < 2^160)
  | _ => false

def tick (destOK : Nat → Bool) (go : Frame → Plan) (pc : Nat) (s : SymStore) (retId : Nat) :
    Op → List Sym → Mem → Plan
  | .base (.push v), st, m => go ⟨pc, .lit v :: st, m, s, retId⟩
  | .base .not, .lit n :: st, m => go ⟨pc, .lit (W - 1 - n) :: st, m, s, retId⟩
  | .base .pop, _ :: st, m => go ⟨pc, st, m, s, retId⟩
  | .base (.dup j), st, m =>
    match dupN j st with
    | some xs => go ⟨pc, xs, m, s, retId⟩
    | none => .invalid
  | .base (.swap j), st, m =>
    match swapN j st with
    | some xs => go ⟨pc, xs, m, s, retId⟩
    | none => .invalid
  | .base .cdload, .lit o :: st, m => go ⟨pc, .arg o :: st, m, s, retId⟩
  | .base .cdsize, st, m => go ⟨pc, .calldataSize :: st, m, s, retId⟩
  | .base .callvalue, st, m => go ⟨pc, .value :: st, m, s, retId⟩
  | .base .shr, .lit n :: a :: st, m => go ⟨pc, .shr n a :: st, m, s, retId⟩
  | .base .shl, .lit n :: .lit a :: st, m =>
    go ⟨pc, .lit (if n < 256 then (a * 2 ^ n) % W else 0) :: st, m, s, retId⟩
  | .caller, st, m => go ⟨pc, .caller :: st, m, s, retId⟩
  | .address, st, m => go ⟨pc, .address :: st, m, s, retId⟩
  | .retSize, st, m => go ⟨pc, .size retId :: st, m, s, retId⟩
  | .retCopy, .lit dst :: .lit off :: .lit len :: st, m =>
    .bounds retId (off + len) (go ⟨pc, st, m.copy retId dst off len, s, retId⟩)
  | .base .and, .lit mask :: a :: st, m =>
    if mask = 2^160 - 1 then go ⟨pc, .low160 a :: st, m, s, retId⟩ else .invalid
  | .base .eq, a :: b :: st, m => go ⟨pc, .eq a b :: st, m, s, retId⟩
  | .base .add, a :: b :: st, m => go ⟨pc, .add a b :: st, m, s, retId⟩
  | .base .sub, a :: b :: st, m => go ⟨pc, .sub a b :: st, m, s, retId⟩
  | .base .gt, a :: b :: st, m => go ⟨pc, .lt b a :: st, m, s, retId⟩
  | .base .lt, a :: b :: st, m => go ⟨pc, .lt a b :: st, m, s, retId⟩
  | .base .iszero, a :: st, m => go ⟨pc, .zero a :: st, m, s, retId⟩
  | .base .mstore, .lit o :: v :: st, m => go ⟨pc, st, m.store o v, s, retId⟩
  | .base .mload, .lit o :: st, m => go ⟨pc, .read m o :: st, m, s, retId⟩
  | .base .keccak, .lit 0 :: .lit 64 :: st, .store (.store m 32 base) 0 key =>
    go ⟨pc, .hash key base :: st, .store (.store m 32 base) 0 key, s, retId⟩
  | .base .keccak, .lit 0 :: .lit 64 :: st, .store (.store m 0 key) 32 base =>
    go ⟨pc, .hash key base :: st, .store (.store m 0 key) 32 base, s, retId⟩
  | .sload, k :: st, m => go ⟨pc, s.load false k :: st, m, s, retId⟩
  | .tload, k :: st, m => go ⟨pc, s.load true k :: st, m, s, retId⟩
  | .sstore, k :: v :: st, m => .write (go ⟨pc, st, m, s.slot k v, retId⟩)
  | .tstore, k :: v :: st, m => .write (go ⟨pc, st, m, s.temp k v, retId⟩)
  | .log n, .lit 0 :: .lit 32 :: st, .store m 0 v =>
    match splitN n st with
    | some (ts, rest) => .write (go ⟨pc, rest, .store m 0 v, s.log ts v, retId⟩)
    | none => .invalid
  | .base .jumpdest, st, m => go ⟨pc, st, m, s, retId⟩
  | .base .jumpi, .lit d :: c :: st, m =>
    if destOK d then branchOn c (go ⟨pc, st, m, s, retId⟩) (go ⟨d, st, m, s, retId⟩)
    else .invalid
  | .base .jump, .lit d :: st, m =>
    if destOK d then
      let dest : Frame := ⟨d, st, m, s, retId⟩
      if d < pc then .back dest else go dest
    else .invalid
  | .base .ret, .lit 0 :: .lit 0 :: _, _ => .ret s none
  | .base .ret, .lit 0 :: .lit 32 :: _, .store _ 0 v => .ret s (some v)
  | .base .revert, .lit 0 :: .lit 0 :: _, _ => .revert
  | .base .revert, .lit 0 :: .lit 36 :: _, .store (.store _ 0 (.lit a)) 32 (.lit b) => .error36 a b
  | .call, .lit gas :: a :: v :: .lit i :: .lit n :: .lit o :: .lit l :: st, m =>
    if decide (gas = W - 1) && a.addrOK && inScope s retId st m then
      let out := m.output (retId+1) o l
      .calls s a v ⟨retId,m,i,n⟩ (go ⟨pc, .lit 0 :: st, out, s, retId+1⟩)
        (go ⟨pc, .lit 1 :: st, out, .root (s.gen+1), retId+1⟩)
    else .invalid
  | .base .staticcall, .lit gas :: a :: .lit i :: .lit n :: .lit o :: .lit l :: st, m =>
    if decide (gas = W - 1) && a.addrOK && inScope s retId st m then
      let out := m.output (retId+1) o l
      .asks s a ⟨retId,m,i,n⟩ (go ⟨pc, .lit 0 :: st, out, s, retId+1⟩)
        (go ⟨pc, .lit 1 :: st, out, s, retId+1⟩)
    else .invalid
  | _, _, _ => .invalid

-- A forward cursor avoids rescanning the entire code prefix at every
-- instruction. Keep the PUSH skip count even at a cut inside immediate
-- data. For earlier destinations fall back to the full code.
structure Cursor where
  pc : Nat
  bytes : List Nat
  skip : Nat

def Cursor.start (code : List Nat) : Cursor := ⟨0, code, 0⟩

def Cursor.advance : Nat → Cursor → Cursor
  | 0, c => c
  | _+1, ⟨pc, [], skip⟩ => ⟨pc, [], skip⟩
  | n+1, ⟨pc, op :: rest, skip⟩ =>
    let left := match skip with
      | 0 => if 0x5f ≤ op ∧ op ≤ 0x7f then op - 0x5f else 0
      | k+1 => k
    advance n ⟨pc+1, rest, left⟩

def Cursor.fetch (code : List Nat) (c : Cursor) (pc : Nat) :=
  if pc < c.pc then TxProto.fetch code pc else decodeAt (drop (pc - c.pc) c.bytes) pc

def Cursor.dest (code : List Nat) (c : Cursor) (d : Nat) :=
  if d < c.pc then isDest code d else elem d (jumpdests c.bytes c.pc c.skip)

-- The exact-slot case of Kernel.chooseOk. Tx cuts additionally retain
-- the complete effect history and reply index. Do not weaken memory.
def Frame.joinOk (actual expected : Frame) : Bool :=
  decide (expected.pc = actual.pc) &&
    Kernel.all2 (fun b a => decide (b = a)) expected.stack actual.stack &&
    (decide (expected.mem = actual.mem) && decide (expected.own = actual.own) &&
     decide (expected.retId = actual.retId))

-- The cut is tested before fetching an instruction, including with zero
-- local fuel. A wrong frame at the requested PC is a failed check.
def walkRegion (code : List Nat) (c : Cursor) (cut : Frame → Option Plan) : Nat → Frame → Plan
  | fuel, f =>
    match cut f with
    | some p => p
    | none => match fuel with
      | 0 => .invalid
      | n+1 =>
        match c.fetch code f.pc with
        | some (op, pc) => tick (c.dest code) (walkRegion code c cut n) pc f.own f.retId op f.stack f.mem
        | none => .invalid

def frameCut (stop : Option Frame) (f : Frame) : Option Plan :=
  if stop.map Frame.pc = some f.pc then some (if stop.any f.joinOk then .join else .invalid) else none

abbrev walkTo (code : List Nat) (c : Cursor) (stop : Option Frame) :=
  walkRegion code c (frameCut stop)

abbrev walk (code : List Nat) := walkTo code (.start code) none

def checkAt (code : List Nat) (c : Cursor) (stop : Option Frame) (n : Nat) (start : Frame)
    (expected : Plan) : Bool :=
  inScope start.own start.retId start.stack start.mem && expected.valid &&
    decide (walkTo code c stop n start = expected)

abbrev checkSegment (code : List Nat) := checkAt code (.start code)
abbrev check (code : List Nat) := checkSegment code none

-- Each link owns one local certificate. Its join leaves refer to the
-- same suffix, regardless of how many paths reach that entry.
inductive Segments where
  | last (start : Frame) (fuel : Nat) (plan : Plan)
  | link (start : Frame) (fuel : Nat) (plan : Plan) (rest : Segments)

def Segments.start : Segments → Frame
  | .last f .. | .link f .. => f

def checkFrom (code : List Nat) : Cursor → Segments → Bool
  | c, .last f n p => checkAt code c none n f p
  | c, .link f n p rest =>
    checkAt code c (some rest.start) n f p &&
      checkFrom code (c.advance (rest.start.pc - c.pc)) rest

def checkSegments (code : List Nat) := checkFrom code (.start code)

def Segments.den (tail : Tail) : Segments → Env → Run
  | .last _ _ p, e => p.den tail e
  | .link _ _ p rest, e => p.eval (rest.den tail) tail e

def Segments.Ready (code : List Nat) (tail : Tail) : Segments → Env → Prop
  | .last _ _ p, e => p.Ready code tail e
  | .link _ _ p rest, e => p.Needs (rest.Ready code tail) code tail e

-- A reusable loop certificate for a fixed destination, zero value and
-- empty payload. Both replies keep just the decreased counter live.
def countedPlan (pc : Nat) (target : Sym) : Plan :=
  let back := fun g => Plan.back
    { pc, stack := [.sub .count (.lit 1)], own := .root g, retId := 1 }
  .branch (.zero .count) (.calls .init target (.lit 0) {} (back 0) (back 1)) (.ret .init none)

end Tarn.TxProto
