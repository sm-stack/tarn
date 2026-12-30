/- Positive and negative runs of the prototype checker. The mutants
   deliberately retain valid jump destinations and balanced stacks. -/
import Test.Tx.Statements
import Test.Tx.AskSlice
import Tarn.Tx.Spec
import Tarn.Tx.Lift
import Tarn.Tx.ActionTypes

namespace Tarn.Tx.Test
open EVM (From)

-- Exercise the real decoder with a nonempty stack tail and arbitrary
-- memory, account, return data and call value. Only BLOCKHASH pops a word.
section
variable (cd : TxCall) (s : Own) (st ret : List Nat) (mem : Nat → Nat)

/-- The frame after a call without an output window, by the status. -/
private def back (st : List Nat) (mem : Nat → Nat) (s : Own) (a : Bool × List Nat) : EVM.State :=
  ⟨1, (if a.1 then 1 else 0) :: st, EVM.writeReply mem 0 0 a.2, s, a.2⟩

private def replied (st : List Nat) (mem : Nat → Nat) (s : Own) : Reply → EVM.State
  | .failed d => back st mem s (false, d)
  | .ok d new l => back st mem (s.afterCall new l) (true, d)

/-- A creation that succeeds empties the return buffer and pushes 160 bits. One
    that fails pushes zero, keeps the account and gives what the initcode
    reverted with. -/
private def created (st : List Nat) (mem : Nat → Nat) (s : Own) : Created → EVM.State
  | .failed d => ⟨1, 0 :: st, mem, s, d⟩
  | .ok a new l => ⟨1, a % 2^160 :: st, mem, s.afterCall new l, []⟩

example : [0x32, 0x3a, 0x40, 0x41, 0x42, 0x43, 0x44, 0x45, 0x46, 0x47, 0x48, 0x4a].all
    (fun b => (decode [b]).isNone) = true := by decide +kernel

example : EVM.step cd [0x32] ⟨0, st, mem, s, ret⟩ =
    .next ⟨1, cd.blockCtx.origin % W :: st, mem, s, ret⟩ := rfl

example : EVM.step cd [0x3a] ⟨0, st, mem, s, ret⟩ =
    .next ⟨1, cd.blockCtx.gasprice % W :: st, mem, s, ret⟩ := rfl

example (n : Nat) : EVM.step cd [0x40] ⟨0, n :: st, mem, s, ret⟩ =
    .next ⟨1, cd.blockCtx.blockhash n % W :: st, mem, s, ret⟩ := rfl

example : EVM.step cd [0x41] ⟨0, st, mem, s, ret⟩ =
    .next ⟨1, cd.blockCtx.coinbase % W :: st, mem, s, ret⟩ := rfl

example : EVM.step cd [0x42] ⟨0, st, mem, s, ret⟩ =
    .next ⟨1, cd.blockCtx.timestamp % W :: st, mem, s, ret⟩ := rfl

example : EVM.step cd [0x43] ⟨0, st, mem, s, ret⟩ =
    .next ⟨1, cd.blockCtx.number % W :: st, mem, s, ret⟩ := rfl

example : EVM.step cd [0x44] ⟨0, st, mem, s, ret⟩ =
    .next ⟨1, cd.blockCtx.prevrandao % W :: st, mem, s, ret⟩ := rfl

example : EVM.step cd [0x45] ⟨0, st, mem, s, ret⟩ =
    .next ⟨1, cd.blockCtx.gaslimit % W :: st, mem, s, ret⟩ := rfl

example : EVM.step cd [0x46] ⟨0, st, mem, s, ret⟩ =
    .next ⟨1, cd.blockCtx.chainid % W :: st, mem, s, ret⟩ := rfl

example : EVM.step cd [0x47] ⟨0, st, mem, s, ret⟩ =
    .next ⟨1, s.store.balance % W :: st, mem, s, ret⟩ := rfl

example : EVM.step cd [0x48] ⟨0, st, mem, s, ret⟩ =
    .next ⟨1, cd.blockCtx.basefee % W :: st, mem, s, ret⟩ := rfl

example : EVM.step cd [0x4a] ⟨0, st, mem, s, ret⟩ =
    .next ⟨1, cd.blockCtx.blobbasefee % W :: st, mem, s, ret⟩ := rfl

example : EVM.step cd [0x40] ⟨0, [], mem, s, ret⟩ = .stuck := rfl

-- SLOTNUM is not part of Osaka and has no rule.
example : [0x4b].all
    (fun b => (EVM.decode [b]).isNone) = true := by decide +kernel

example : EVM.step cd [0x4b] ⟨0, st, mem, s, ret⟩ = .stuck := rfl

-- RETURNDATASIZE is a word whatever the length of the buffer.
example : EVM.step cd [0x3d] ⟨0, st, mem, s, ret⟩ =
    .next ⟨1, ret.length % W :: st, mem, s, ret⟩ := rfl

example : EVM.step cd [0x5a] ⟨0, st, mem, s, ret⟩ =
    .exit (.ask .gas s fun g => ⟨1, g % W :: st, mem, s, ret⟩) := rfl

-- EXTCODESIZE asks of the low 160 bits, as the EVM does.
example (a : Nat) : EVM.step cd [0x3b] ⟨0, a :: st, mem, s, ret⟩ =
    .exit (.ask (.codeSize (a % 2^160)) s fun n => ⟨1, n % W :: st, mem, s, ret⟩) := rfl

-- A balance and a code hash are questions even about the own account.
example (a : Nat) : EVM.step cd [0x31] ⟨0, a :: st, mem, s, ret⟩ =
    .exit (.ask (.balance (a % 2^160)) s fun n => ⟨1, n % W :: st, mem, s, ret⟩) := rfl

example (a : Nat) : EVM.step cd [0x3f] ⟨0, a :: st, mem, s, ret⟩ =
    .exit (.ask (.codeHash (a % 2^160)) s fun n => ⟨1, n % W :: st, mem, s, ret⟩) := rfl

example (i : Nat) : EVM.step cd [0x49] ⟨0, i :: st, mem, s, ret⟩ =
    .next ⟨1, cd.blockCtx.blobhash i % W :: st, mem, s, ret⟩ := rfl

-- SELFDESTRUCT names the account that takes the balance, and halts in a
-- static frame.
example (to : Nat) : EVM.step cd [0xff] ⟨0, to :: st, mem, s, ret⟩ =
    if cd.static then .exit (.done .halts) else .exit (.done (.destroys (to % 2^160) s)) := rfl

-- A query's handler gets a revert, before and after a question.
example (e : List Nat) (k : List Nat → Query Nat) :
    (tryCatch (throw e) k : Query Nat).toTx cd s = (k e).toTx cd s := rfl
example (k : List Nat → Query Nat) :
    (tryCatch (Query.gas >>= fun _ => throw [1]) k : Query Nat).toTx cd s =
      .ask .gas s fun _ => (k [1]).toTx cd s := rfl

-- CALLCODE pops a value and DELEGATECALL has none. EIP-214 stops only a
-- CALL with value in a static frame, so neither looks at the flag.
example (gas v : Nat) : EVM.step cd [0xf2] ⟨0, gas :: 7 :: v :: 0 :: 0 :: 0 :: 0 :: st, mem, s, ret⟩ =
    .exit (.ask (.callcode 7 v gas []) s (replied st mem s)) := rfl

example (gas : Nat) : EVM.step cd [0xf4] ⟨0, gas :: 7 :: 0 :: 0 :: 0 :: 0 :: st, mem, s, ret⟩ =
    .exit (.ask (.delegate 7 gas []) s (replied st mem s)) := rfl

example : EVM.step cd [0xf2] ⟨0, 0 :: 2^160 :: 0 :: 0 :: 0 :: 0 :: 0 :: st, mem, s, ret⟩ = .stuck := rfl
example : EVM.step cd [0xf4] ⟨0, 0 :: 2^160 :: 0 :: 0 :: 0 :: 0 :: st, mem, s, ret⟩ = .stuck := rfl

private theorem step_at {cd : TxCall} {b : Nat} {op : EVM.Instr} {m : EVM.State} (at_ : EVM.fetch [b] m.pc = some (op, 1)) :
    EVM.step cd [b] m = EVM.execute cd [b] m 1 op := by unfold EVM.step; rw [at_]

-- CALL records any gas operand. Only the address is checked.
example (gas : Nat) : ∃ k, EVM.step cd [0xf1] ⟨0, [gas, 7, 0, 0, 0, 0, 0], mem, s, ret⟩ =
    .exit (.ask (.call 7 0 gas []) s k) := by
  refine ⟨replied [] mem s, ?_⟩
  rw [step_at rfl]
  simp [EVM.execute, bytesAt]; rfl

example (gas : Nat) :
    EVM.step cd [0xf1] ⟨0, [gas, 2^160, 0, 0, 0, 0, 0], mem, s, ret⟩ = .stuck := rfl

-- STATICCALL: a gas operand of W - 1 cannot open a call, and any other
-- cannot run a closed one, whatever the chain says of the address.
example (h : cd.chain.codeAt 32 = []) :
    EVM.step cd [0xfa] ⟨0, [W-1, 32, 0, 0, 0, 0], mem, s, ret⟩ = .stuck := by
  rw [step_at rfl]; simp [EVM.execute, h, show Precompile.ofAddr 32 = none from rfl]

example (gas addr : Nat) (hg : gas ≠ W-1) (ha : addr < 2^160) :
    EVM.step cd [0xfa] ⟨0, [gas, addr, 0, 0, 0, 0], mem, s, ret⟩ =
      .exit (.ask (.static addr gas []) s (back [] mem s)) := by
  rw [step_at rfl]; simp [EVM.execute, hg, Nat.not_le.mpr ha, bytesAt]; rfl

example (gas : Nat) :
    EVM.step cd [0xfa] ⟨0, [gas, 2^160, 0, 0, 0, 0], mem, s, ret⟩ = .stuck := by
  rw [step_at rfl]; simp [EVM.execute]

-- EXTCODECOPY of an account without code in `codeAt` is one question, and
-- one of an account with code is none.
example (addr : Nat) (h : cd.chain.codeAt (addr % 2^160) = []) :
    EVM.step cd [0x3c] ⟨0, [addr, 0, 0, 32], mem, s, ret⟩ =
      .exit (.ask (.code (addr % 2^160)) s fun bs => ⟨1, [], Tarn.copyCode bs 0 0 32 mem, s, ret⟩) := by
  rw [step_at rfl]; simp [EVM.execute, h]; rfl

example (addr : Nat) (h : (cd.chain.codeAt (addr % 2^160)).isEmpty = false) :
    EVM.step cd [0x3c] ⟨0, [addr, 0, 0, 32], mem, s, ret⟩ =
      .next ⟨1, [], Tarn.copyCode (cd.chain.codeAt (addr % 2^160)) 0 0 32 mem, s, ret⟩ := by
  rw [step_at rfl]; simp only [EVM.execute]
  cases known : cd.chain.codeAt (addr % 2^160) with
  | nil => rw [known] at h; cases h
  | cons => rfl

-- A creation is a question about the bytes in memory. In a static frame it
-- halts, and so does one of more than 49152 bytes. The flag is read first.
example (v salt : Nat) (h : cd.static = false) :
    EVM.step cd [0xf0] ⟨0, v :: 0 :: 1 :: st, mem, s, ret⟩ =
      .exit (.ask (.create v none [mem 0 % 256]) s (created st mem s)) ∧
    EVM.step cd [0xf5] ⟨0, v :: 0 :: 1 :: salt :: st, mem, s, ret⟩ =
      .exit (.ask (.create v (some salt) [mem 0 % 256]) s (created st mem s)) := by
  constructor
  · rw [step_at rfl]; simp [EVM.execute, h, EVM.initLimit, bytesAt]; rfl
  · rw [step_at rfl]; simp [EVM.execute, h, EVM.initLimit, bytesAt]; rfl

example (v off len salt : Nat) (h : cd.static = true) :
    EVM.step cd [0xf0] ⟨0, v :: off :: len :: st, mem, s, ret⟩ = .exit (.done .halts) ∧
    EVM.step cd [0xf5] ⟨0, v :: off :: len :: salt :: st, mem, s, ret⟩ = .exit (.done .halts) := by
  constructor
  · rw [step_at rfl]; simp [EVM.execute, h]
  · rw [step_at rfl]; simp [EVM.execute, h]

example (v off salt : Nat) :
    EVM.step cd [0xf0] ⟨0, v :: off :: 49153 :: st, mem, s, ret⟩ = .exit (.done .halts) ∧
    EVM.step cd [0xf5] ⟨0, v :: off :: 49153 :: salt :: st, mem, s, ret⟩ = .exit (.done .halts) := by
  constructor
  · rw [step_at rfl]; simp [EVM.execute, EVM.initLimit]
  · rw [step_at rfl]; simp [EVM.execute, EVM.initLimit]

example : EVM.step cd [0xf5] ⟨0, [0, 0, 0], mem, s, ret⟩ = .stuck := rfl

end

-- Remove the acquisition, or discard the balance and amount without
-- writing anything. Each program still yields a complete symbolic tree.
def noLock := withdrawWith [] subtract
def noDebit := withdrawWith acquire [0x50,0x50]

theorem reject_missing_lock : (walk noLock 40 entry).valid = true ∧
    check noLock 40 entry withdrawPlan = false := by decide +kernel

theorem reject_missing_debit : (walk noDebit 40 entry).valid = true ∧
    check noDebit 40 entry withdrawPlan = false := by decide +kernel

-- On full withdrawal we can emit literal zero instead of SUB.
def clearBalance := withdrawWith acquire [0x50,0x50,0x5f,0x33,0x55]

theorem clear_checked :
    check clearBalance 40 entry (withdrawPlanWith (.lit 0)) = true := by decide +kernel

theorem full_withdraw_runs (cd : TxCall) (pre : Own)
    (full : cd.toCall 0 = pre.slot cd.sender % W) :
    Runs cd pre clearBalance (withdraw cd pre) := by
  have eq : withdraw cd pre =
      (withdrawPlanWith (.lit 0)).den (fun _ => .halts) (Env.start cd pre 0) := by
    simp only [withdraw, withdrawPlanWith, release, LOCK]
    tx_spine
    tx_effects
    tx_finish
  rw [eq]
  refine check_sound clear_checked _ (Env.start cd pre 0) ?_
  simp [withdrawPlanWith, release, Plan.Ready, Plan.Needs]

theorem reject_missing_clear :
    check noDebit 40 entry (withdrawPlanWith (.lit 0)) = false := by decide +kernel

-- Read twice or reuse via DUP1. Also forward both writes to key zero.
def finish : List Nat := [0x01,0x5f,0x52,0x60,32,0x5f,0xf3]
def readTwice : Plan := .ret .init (some (.add (.slot 0 .caller) (.slot 0 .caller)))

example : check ([0x33,0x54,0x33,0x54] ++ finish) 12 entry readTwice = true ∧
    check ([0x33,0x54,0x80] ++ finish) 12 entry readTwice = true := by decide +kernel

def writes : List Nat := [0x60,9,0x5f,0x55, 0x60,7,0x5f,0x5d]
def dirty := SymStore.temp (.slot .init (.lit 0) (.lit 9)) (.lit 0) (.lit 7)
def reload : List Nat := [0x5f,0x54,0x5f,0x5c] ++ finish
def cached : List Nat := [0x60,9,0x60,7] ++ finish
def known := Plan.ret dirty (some (.add (.lit 7) (.lit 9)))
def changed := Plan.ret (.root 1) (some (.add (.temp 1 (.lit 0)) (.slot 1 (.lit 0))))

example : check (writes ++ reload) 20 entry (.write (.write known)) = true ∧
    check (writes ++ cached) 20 entry (.write (.write known)) = true := by decide +kernel

-- A CALL to address 1 still opens the world. Only its failed continuation
-- may reuse both values. An open STATICCALL always keeps both.
def invoke : List Nat := [0x5f,0x5f,0x5f,0x5f,0x5f,0x60,1,0x5f,0x19,0xf1,0x50]
def query : List Nat := [0x5f,0x5f,0x5f,0x5f,0x60,32,0x60,1,0x19,0xfa,0x50]
-- Replace NOT with JUMPDEST, leaving the pushed word as the gas operand.
-- `closedGas` asks for W - 1, which only a closed call may pass.
-- Another mutant supplies an out-of-range address.
def zeroGas := invoke.set 8 0x5b
def oneAskGas := query.set 8 0x5b
def closedGas := query.set 7 0
def largeTarget := invoke.take 5 ++ [0x74,1] ++ List.replicate 20 0 ++ invoke.drop 7

theorem reject_call_operands :
    let p := fun gas => Plan.calls .init (.lit 1) (.lit 0) gas {} .revert .revert
    let q := fun gas => Plan.asks .init (.lit 32) gas {} .revert .revert
    check (invoke ++ abortCode) 16 entry (p (W-1)) = true ∧
    check (zeroGas ++ abortCode) 16 entry (p (W-1)) = false ∧
    check (zeroGas ++ abortCode) 16 entry (p 0) = true ∧
    check (query ++ abortCode) 16 entry (q (W-2)) = true ∧
    check (oneAskGas ++ abortCode) 16 entry (q (W-2)) = false ∧
    check (oneAskGas ++ abortCode) 16 entry (q 1) = true ∧
    check (closedGas ++ abortCode) 16 entry (q (W-1)) = false ∧
    check (largeTarget ++ abortCode) 16 entry
      (.calls .init (.lit (2^160)) (.lit 0) (W-1) {} .revert .revert) = false := by
  decide +kernel

def acrossCall := Plan.write (.write (.calls dirty (.lit 1) (.lit 0) (W-1) {} known changed))
def acrossAsk := Plan.write (.write (.asks dirty (.lit 32) (W-2) {} known known))

theorem call_invalidates :
    check (writes ++ invoke ++ reload) 32 entry acrossCall = true ∧
    check (writes ++ invoke ++ cached) 32 entry acrossCall = false := by decide +kernel

theorem ask_preserves :
    check (writes ++ query ++ reload) 32 entry acrossAsk = true ∧
    check (writes ++ query ++ cached) 32 entry acrossAsk = true := by decide +kernel

-- Both programs revert after the interaction, so only the observation
-- at the node can distinguish the writes. Even the write counts agree.
def wrongLock : List Nat := [0x60,9,0x5f,0x55, 0x60,0,0x5f,0x5d]
def abort : List Nat := [0x5f,0x5f,0xfd]
def atCall := Plan.write (.write (.calls dirty (.lit 1) (.lit 0) (W-1) {} .revert .revert))
def atAsk := Plan.write (.write (.asks dirty (.lit 32) (W-2) {} .revert .revert))

theorem barriers :
    check (writes ++ invoke ++ abort) 24 entry atCall = true ∧
    check (wrongLock ++ invoke ++ abort) 24 entry atCall = false ∧
    check (writes ++ query ++ abort) 24 entry atAsk = true ∧
    check (wrongLock ++ query ++ abort) 24 entry atAsk = false := by decide +kernel

-- No assumption on the target. It may even be a satellite of the chain.
theorem ask_runs (cd : TxCall) (pre : Own) :
    Runs cd pre (writes ++ query ++ cached)
      (acrossAsk.den (fun _ => .halts) (Env.start cd pre 0)) := by
  refine check_sound ask_preserves.2 _ (Env.start cd pre 0) ?_
  exact ⟨fun _ => trivial, fun _ => trivial⟩

example (cd : TxCall) (pre : Own) :
    Runs cd pre (query ++ [0x5f,0x5f,0xf3]) ((static 32 (W-2) [] >>= fun _ => pure []) cd pre) := by
  have h : check (query ++ [0x5f,0x5f,0xf3]) 16 entry
      (.asks .init (.lit 32) (W-2) {} (.ret .init none) (.ret .init none)) = true := by decide +kernel
  have run := check_sound h (fun _ => .halts) (Env.start cd pre 0)
    ⟨fun _ => trivial, fun _ => trivial⟩
  simp [Plan.den, Plan.eval, Sym.den, SymStore.den] at run
  exact run

-- STATICCALL with all the gas resolves both kinds of closed target
-- without an ask.
def closedQuery (addr : Nat) := [0x5f,0x5f,0x5f,0x5f,0x60,addr,0x5f,0x19,0xfa,0x50]

def closedContext : TxCall :=
  ⟨⟨fun _ => 0, 0, 0, { hash := fun _ => 0, codeAt := fun _ => [0x5f,0x5f,0xf3] }⟩, 0, true, 0,
    ⟨0, 0, 1, 0, 0, 0, 0, 0, 0, 0, fun _ => 0, fun _ => 0, 0⟩⟩

example (pre : Own) :
    Runs closedContext pre (closedQuery 32 ++ [0x5f,0x5f,0xf3]) (.returns [] pre) ∧
    Runs closedContext pre (closedQuery 1 ++ [0x5f,0x5f,0xf3]) (.returns [] pre) := by
  exact ⟨⟨16, rfl⟩, ⟨16, rfl⟩⟩

-- The same satellite is a question when the call names its gas.
example (pre : Own) :
    Runs closedContext pre (query ++ abortCode)
      (.ask (.static 32 (W-2) []) pre fun _ => .reverts []) :=
  ⟨16, _, rfl, fun _ => ⟨8, rfl⟩⟩

-- Both closed routes retain the complete buffer despite an empty window.
def closedBuffers : TxCall :=
  { closedContext with chain := {
      hash := fun _ => 0
      precompile := fun _ _ => some [7,8]
      codeAt := fun _ => [0x60,3,0x5f,0xfd] } }

def readBuffer := [0x3d,0x5f,0x5f,0x3e,0x3d,0x5f,0xf3]

theorem closed_retained (pre : Own) :
    Runs closedBuffers pre (closedQuery 32 ++ readBuffer) (.raw [0,0,0] pre) ∧
    Runs closedBuffers pre (closedQuery 1 ++ readBuffer) (.raw [7,8] pre) := by
  exact ⟨⟨20, rfl⟩, ⟨20, rfl⟩⟩

-- Observe reads directly in SSTORE keys and values, before any arithmetic
-- or MSTORE could mask an out-of-range result.
theorem masked_reads (cd : TxCall) (pre : Own) :
    Runs { cd with static := false } pre
      [0x33,0x30,0x55,0x5f,0x5c,0x5f,0x54,0x55,0x5f,0x5f,0xf3]
      (.returns [] (let s := pre.sstore (cd.self % 2^160) (cd.sender % 2^160)
                    s.sstore (s.slot 0 % W) (s.temp 0 % W))) := by
  rw [show cd.sender % 2^160 = cd.sender from Nat.mod_mod _ _]
  exact ⟨12, rfl⟩

-- A log topic is observable even if the caller subsequently reverts.
def event (topic : Nat) : List Nat :=
  [0x60,8,0x5f,0x52, 0x5f,0x5f,0x60,topic,0x60,32,0x5f,0xa3]

def logged := SymStore.log .init [.lit 1, .lit 0, .lit 0] (.lit 8)
def eventInput : Input := {mem := .store .empty 0 (.lit 8)}
def logCall := Plan.write (.calls logged (.lit 1) (.lit 0) (W-1) eventInput .revert .revert)
def logAsk := Plan.write (.asks logged (.lit 32) (W-2) eventInput .revert .revert)

theorem log_visible :
    check (event 1 ++ invoke ++ abort) 28 entry logCall = true ∧
    check (event 2 ++ invoke ++ abort) 28 entry logCall = false ∧
    check (event 1 ++ query ++ abort) 28 entry logAsk = true ∧
    check (event 2 ++ query ++ abort) 28 entry logAsk = false := by decide +kernel

-- DUP1 consumes the original snapshot where a fresh ADDRESS/SLOAD was
-- required. Preserve length, branch targets, stack height and validity.
def staleDelta := deltaWith [0x80,0x5b]

theorem reject_stale_delta : (walk staleDelta 48 entry).valid = true ∧
    check staleDelta 48 entry deltaPlan = false ∧
    checkSegments staleDelta deltaPath = false := by decide +kernel

-- The saved value in memory is still from generation 0 on either branch.
def saved := Mem.store .empty 0 (.slot 0 .caller)
def savedPlan := Plan.calls .init (.lit 1) (.lit 0) (W-1) {mem := saved}
  (.ret .init (some (.read saved 0))) (.ret (.root 1) (some (.read saved 0)))

theorem saved_across_call :
    check ([0x33,0x54,0x5f,0x52] ++ invoke ++ [0x5f,0x51,0x5f,0x52,0x60,32,0x5f,0xf3])
      28 entry savedPlan = true := by decide +kernel

-- In a two-call sequence the last buffer always has index 2. The
-- storage generation can be 0, 1 or 2 depending on the two success bits.
def twoCalls : Plan :=
  let result := fun g => Plan.ret (.root g)
    (some (.add (.slot g .caller) (.add (.size 2) (.size 1))))
  let second := fun g => Plan.calls (.root g) (.lit 1) (.lit 0) (W-1) {retId := 1}
    (result g) (result (g+1))
  .calls .init (.lit 1) (.lit 0) (W-1) {} (second 0) (second 1)

theorem independent_indices :
    check (invoke ++ [0x3d] ++ invoke ++ [0x3d,0x01,0x33,0x54] ++ finish)
      40 entry twoCalls = true := by decide +kernel

-- Arbitrary initial frames must not mention the as-yet unknown reply.
example : (walk (invoke ++ abort) 24 {entry with stack := [.slot 1 .caller]}).valid = false ∧
    (walk (invoke ++ abort) 24 {entry with mem := .store .empty 0 (.size 1)}).valid = false := by
  decide +kernel

def staticRun (cd : TxCall) (pre : Own) (code : List Nat) :=
  Runs { cd with static := true } pre code .halts

def logOp (op : Nat) := [0x5f,0x5f,0x5f,0x5f,0x5f,0x5f,op]

theorem static_halts (cd : TxCall) (pre : Own) :
    staticRun cd pre [0x5f,0x5f,0x55] ∧ staticRun cd pre [0x5f,0x5f,0x5d] ∧
    staticRun cd pre (logOp 0xa0) ∧ staticRun cd pre (logOp 0xa1) ∧
    staticRun cd pre (logOp 0xa2) ∧ staticRun cd pre (logOp 0xa3) ∧
    staticRun cd pre (logOp 0xa4) ∧
    staticRun cd pre [0x5f,0x5f,0x5f,0x5f,0x60,1,0x5f,0x5f,0x19,0xf1] := by
  repeat' apply And.intro
  all_goals exact ⟨9, rfl⟩

-- A zero-value CALL in static context still expects a Reply, even at
-- the address of a precompile.
example (cd : TxCall) (pre : Own) :
    Runs { cd with static := true } pre (invoke ++ abort)
      (.ask (.call 1 0 (W-1) []) pre fun _ => .reverts []) := by
  unfold Runs EVM.Runs
  rw [From]
  refine ⟨9, _, rfl, ?_⟩
  intro r
  cases r <;> exact ⟨4, rfl⟩

-- The second segment spins for an arbitrary number of iterations chosen
-- by the reply's world. The proof uses a separate bound per reply.
def spinCode : List Nat := [
  0x60,20,0x56,                           -- entry jumps over the loop
  0x5b,0x80,0x15,0x60,16,0x57,            -- loop head at 3
  0x60,1,0x90,0x03,0x60,3,0x56,           -- decrement, jump
  0x5b,0x5f,0x5f,0xf3,0x5b] ++ invoke ++ [0x5f,0x54,0x60,3,0x56]

def spinTail : Tail := fun m => .pure [] m.own
def spinHead : Frame := { pc := 3, stack := [.count] }
def spinPlan := Plan.branch (.zero .count)
  (.back {spinHead with stack := [.sub .count (.lit 1)]}) (.ret .init none)

private theorem spin (cd : TxCall) (pre : Own) (n : Nat) (d : List Nat) (hn : n < W) :
    From cd spinCode ⟨3, [n], fun _ => 0, pre, d⟩ (.pure [] pre) := by
  have checked : check spinCode 14 spinHead spinPlan = true := by decide +kernel
  induction n generalizing d with
  | zero =>
    exact check_sound checked spinTail (Env.start cd pre 0 d)
      (by simp [spinPlan, Plan.Ready, Plan.Needs, spinHead, Sym.den, Env.start])
  | succ n ih =>
    have run := check_sound checked spinTail (Env.start cd pre (n+1) d)
      (by simp [spinPlan, Plan.Ready, Plan.Needs, spinHead, Frame.den, EVM.frame, Mem.den, Sym.den,
          SymStore.den, Env.start, spinTail,
          Nat.mod_eq_of_lt (show n < W by omega), ih _ (by omega)])
    simpa [spinHead, Frame.den, EVM.frame, Sym.den, SymStore.den, Mem.den, Env.start, spinPlan, Plan.den, Plan.eval,
      spinTail] using run

theorem reply_dependent_fuel (cd : TxCall) (pre : Own) :
    Runs cd pre spinCode (.ask (.call 1 0 (W-1) []) pre fun
      | .failed _ => .pure [] pre
      | .ok _ world added => .pure [] (pre.afterCall world added)) := by
  let back := fun g => Plan.back
    { pc := 3, stack := [.slot g (.lit 0)], own := .root g, retId := 1 }
  have checked : check spinCode 20 entry (.calls .init (.lit 1) (.lit 0) (W-1) {} (back 0) (back 1)) =
      true := by decide +kernel
  have run := check_sound checked spinTail (Env.start cd pre 0)
    ⟨fun d => spin cd pre (pre.slot 0 % W) d (Nat.mod_lt _ (by decide)),
     fun d s added => spin cd (pre.afterCall s added) (s.slot 0 % W) d (Nat.mod_lt _ (by decide))⟩
  simp [entry, Frame.den, Mem.den, back, Plan.den, Plan.eval, Sym.den, SymStore.den, spinTail, Env.start,
    Env.success, Env.reply, SymStore.gen, Input.den, bytesAt] at run
  refine Eq.mp (congrArg (From cd spinCode _) (congrArg (RunWith.ask _ _) ?_)) run
  funext r
  cases r <;> rfl

-- Both branches have the right PC. Changing even one history index,
-- stack item, memory write, or event invalidates the cut.
theorem reject_stale_join :
    checkSegment Relay.code (some { Relay.joined with own := .init }) 26
      Relay.fork Relay.diamond = false ∧
    checkSegment Relay.code (some { Relay.joined with retId := 0 }) 26
      Relay.fork Relay.diamond = false ∧
    checkSegment Relay.code (some { Relay.joined with stack := [] }) 26
      Relay.fork Relay.diamond = false ∧
    checkSegment Relay.code (some { Relay.joined with mem := .empty }) 26
      Relay.fork Relay.diamond = false := by decide +kernel

theorem reject_missing_event :
    let noLog := SymStore.temp (.slot .init (.lit 7) (.arg 0)) (.lit 0) (.lit 1)
    checkSegment Relay.code (some { Relay.fork with own := noLog }) 18 entry
      (.write (.write (.write .join))) = false := by decide +kernel

-- A successful or failed STATICCALL joins with the same symbolic frame
-- but distinct concrete buffers. The following CALL updates retId again.
def mixed : Segments :=
  let result := fun gen => Plan.ret (.root gen) (some (.add (.size 2) (.size 1)))
  .link entry 11 (.asks .init (.lit 32) (W-2) {} .join .join) <|
  .last { pc := query.length, retId := 1 } 24
    (.calls .init (.lit 1) (.lit 0) (W-1) {retId := 1} (result 0) (result 1))

theorem mixed_checked :
    checkSegments (query ++ [0x3d] ++ invoke ++ [0x3d] ++ finish) mixed = true := by
  tx_check_segments mixed

theorem mixed_runs (cd : TxCall) (pre : Own) :
    Runs cd pre (query ++ [0x3d] ++ invoke ++ [0x3d] ++ finish)
      (.ask (.static 32 (W-2) []) pre fun a =>
        .ask (.call 1 0 (W-1) []) pre fun
          | .failed r => .pure [(r.length + a.2.length) % W] pre
          | .ok r w added => .pure [(r.length + a.2.length) % W] (pre.afterCall w added)) := by
  have h := checkSegments_sound mixed_checked (fun _ => .halts) (Env.start cd pre 0)
    ⟨fun _ => ⟨fun _ => trivial, fun _ _ _ => trivial⟩,
     fun _ => ⟨fun _ => trivial, fun _ _ _ => trivial⟩⟩
  simp [mixed, Segments.den, Plan.den, Plan.eval, SymStore.den, SymStore.gen,
    Sym.den, Env.start, Env.reply, Env.success, Input.den, bytesAt] at h
  refine Eq.mp (congrArg (From cd _ _) (congrArg (RunWith.ask _ _) ?_)) h
  funext a
  refine congrArg (RunWith.ask _ _) ?_
  funext r
  cases r <;> rfl

-- Preserve instruction widths and destinations. A non-decreasing counter
-- on the back edge or a lost final buffer at the exit breaks the invariant.
theorem reject_loop_mutations :
    checkSegments (Relay.code.set 21 0) Relay.loopPath = false ∧
    checkSegments (Relay.code.set (Relay.exitPC + 4) 0x5f) Relay.loopPath = false := by
  decide +kernel

-- JUMPDEST in PUSH data remains invalid after advancing the cursor.
theorem reject_immediate_dest :
    let code := [0x5f,0x50,0x60,0x5b,0x50,0x60,3,0x56]
    let path := Segments.link entry 2 .join (.last { pc := 2 } 5 (.back { pc := 3 }))
    checkSegments code path = false := by decide +kernel

-- Two GAS in one state may get different answers, so no postcondition can
-- make the two words equal. A bound that holds of every answer carries over.
theorem gas_answers_differ (cd : TxCall) (s : Own) :
    ¬ Run.wp (fun _ _ _ => True) (AskSlice.twice cd s) fun r => ∃ g, r = .returns [g,g] s := by
  intro h
  obtain ⟨g,eq⟩ := h (0 : Nat) trivial (1 : Nat) trivial
  injection eq with eq
  injection eq with a rest
  injection rest with b
  exact absurd (a.trans b.symm) (by decide)

def smallGas : Allowed := fun q _ => match q with
  | .gas => fun g => g ≤ 30000000
  | _ => fun _ => True

theorem gas_answers_bounded (cd : TxCall) (s : Own) :
    Run.wp smallGas (AskSlice.twice cd s) fun r =>
      ∃ a b, r = .returns [a,b] s ∧ a ≤ 30000000 ∧ b ≤ 30000000 :=
  fun _ ha _ hb => ⟨_,_,rfl,Nat.le_trans (Nat.mod_le _ _) ha,Nat.le_trans (Nat.mod_le _ _) hb⟩

end Tarn.Tx.Test

open Tarn.Tx

/-- info: 'Tarn.Tx.Test.reply_dependent_fuel' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Test.reply_dependent_fuel

/-- info: 'Tarn.Tx.Run.bind_assoc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Run.bind_assoc

/-- info: 'Tarn.Tx.Run.bind_pure' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Run.bind_pure

/-- info: 'Tarn.Tx.Tx.pure_bind' does not depend on any axioms -/
#guard_msgs in #print axioms Tx.pure_bind

/-- info: 'Tarn.Tx.Tx.bind_pure' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Tx.bind_pure

/-- info: 'Tarn.Tx.Tx.bind_assoc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Tx.bind_assoc

/-- info: 'Tarn.Tx.lawfulTx' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms lawfulTx

/-- info: 'Tarn.Tx.SymStore.load_den' depends on axioms: [propext] -/
#guard_msgs in #print axioms SymStore.load_den

/-- info: 'Tarn.Tx.check_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms check_sound

/-- info: 'Tarn.Tx.transfer_checked' depends on axioms: [propext] -/
#guard_msgs in #print axioms transfer_checked

/-- info: 'Tarn.Tx.withdraw_checked' depends on axioms: [propext] -/
#guard_msgs in #print axioms withdraw_checked

/-- info: 'Tarn.Tx.batch_checked' depends on axioms: [propext] -/
#guard_msgs in #print axioms batch_checked

/-- info: 'Tarn.Tx.transfer_runs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms transfer_runs

/-- info: 'Tarn.Tx.withdraw_runs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms withdraw_runs

/-- info: 'Tarn.Tx.loop_calls_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms loop_calls_sound

/-- info: 'Tarn.Tx.batchCall_runs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms batchCall_runs

/-- info: 'Tarn.Tx.transfer_modes' depends on axioms: [propext] -/
#guard_msgs in #print axioms transfer_modes

/-- info: 'Tarn.Tx.withdraw_modes' depends on axioms: [propext] -/
#guard_msgs in #print axioms withdraw_modes

/-- info: 'Tarn.Tx.batch_modes' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms batch_modes

/-- info: 'Tarn.Tx.reply_count_modes' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms reply_count_modes

/-- info: 'Tarn.Tx.withdraw_safe' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms withdraw_safe

/-- info: 'Tarn.Tx.withdraw_live' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms withdraw_live

/-- info: 'Tarn.Tx.withdraw_post' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms withdraw_post

/-- info: 'Tarn.Tx.Test.gas_answers_differ' does not depend on any axioms -/
#guard_msgs in #print axioms Test.gas_answers_differ

/-- info: 'Tarn.Tx.Run.wp_mono' does not depend on any axioms -/
#guard_msgs in #print axioms Run.wp_mono

/-- info: 'Tarn.Tx.withdraw_failed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms withdraw_failed

/-- info: 'Tarn.Tx.Test.reject_missing_lock' depends on axioms: [propext] -/
#guard_msgs in #print axioms Test.reject_missing_lock

/-- info: 'Tarn.Tx.Test.reject_missing_debit' depends on axioms: [propext] -/
#guard_msgs in #print axioms Test.reject_missing_debit

/-- info: 'Tarn.Tx.Test.full_withdraw_runs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Test.full_withdraw_runs

/-- info: 'Tarn.Tx.Test.reject_missing_clear' depends on axioms: [propext] -/
#guard_msgs in #print axioms Test.reject_missing_clear

/-- info: 'Tarn.Tx.Test.call_invalidates' depends on axioms: [propext] -/
#guard_msgs in #print axioms Test.call_invalidates

/-- info: 'Tarn.Tx.Test.ask_preserves' depends on axioms: [propext] -/
#guard_msgs in #print axioms Test.ask_preserves

/-- info: 'Tarn.Tx.Test.barriers' depends on axioms: [propext] -/
#guard_msgs in #print axioms Test.barriers

/-- info: 'Tarn.Tx.Test.ask_runs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Test.ask_runs

/-- info: 'Tarn.Tx.Test.log_visible' depends on axioms: [propext] -/
#guard_msgs in #print axioms Test.log_visible

/-- info: 'Tarn.Tx.Test.static_halts' depends on axioms: [propext] -/
#guard_msgs in #print axioms Test.static_halts

/-- info: 'Tarn.EVM.lift_exec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Tarn.EVM.lift_exec

/-- info: 'Tarn.EVM.lift_runs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Tarn.EVM.lift_runs

/-- info: 'Tarn.Tx.transfer_normalized' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms transfer_normalized

/-- info: 'Tarn.Tx.Legacy.transfer_normalized' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Legacy.transfer_normalized

/-- info: 'Tarn.Tx.balanceDelta_normalized' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms balanceDelta_normalized

/-- info: 'Tarn.Tx.balanceDelta_runs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms balanceDelta_runs

/-- info: 'Tarn.Tx.copy_runs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms copy_runs

/-- info: 'Tarn.Tx.transfer_conserves' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms transfer_conserves

/-- info: 'Tarn.Tx.Extends.live' depends on axioms: [propext] -/
#guard_msgs in #print axioms Extends.live

/-- info: 'Tarn.Tx.delta_checked' depends on axioms: [propext] -/
#guard_msgs in #print axioms delta_checked

/-- info: 'Tarn.Tx.copy_checked' depends on axioms: [propext] -/
#guard_msgs in #print axioms copy_checked

/-- info: 'Tarn.Tx.Test.reject_stale_delta' depends on axioms: [propext] -/
#guard_msgs in #print axioms Test.reject_stale_delta

/-- info: 'Tarn.Tx.Test.saved_across_call' depends on axioms: [propext] -/
#guard_msgs in #print axioms Test.saved_across_call

/-- info: 'Tarn.Tx.Test.closed_retained' depends on axioms: [propext] -/
#guard_msgs in #print axioms Test.closed_retained

/-- info: 'Tarn.Tx.Test.masked_reads' depends on axioms: [propext] -/
#guard_msgs in #print axioms Test.masked_reads

/-- info: 'Tarn.Tx.Test.independent_indices' depends on axioms: [propext] -/
#guard_msgs in #print axioms Test.independent_indices

/-- info: 'Tarn.Tx.checkAt_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms checkAt_sound

/-- info: 'Tarn.Tx.checkSegments_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms checkSegments_sound

/-- info: 'Tarn.Tx.delta_segments_checked' depends on axioms: [propext] -/
#guard_msgs in #print axioms delta_segments_checked

/-- info: 'Tarn.Tx.Relay.dispatch_checked' depends on axioms: [propext] -/
#guard_msgs in #print axioms Relay.dispatch_checked

/-- info: 'Tarn.Tx.Relay.loop_checked' depends on axioms: [propext] -/
#guard_msgs in #print axioms Relay.loop_checked

/-- info: 'Tarn.Tx.Relay.notifications_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Relay.notifications_sound

/-- info: 'Tarn.Tx.Relay.relay_runs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Relay.relay_runs

/-- info: 'Tarn.Tx.Diamonds.fork_counts' depends on axioms: [propext] -/
#guard_msgs in #print axioms Diamonds.fork_counts

/-- info: 'Tarn.Tx.Diamonds.meaning' depends on axioms: [propext] -/
#guard_msgs in #print axioms Diamonds.meaning

/-- info: 'Tarn.Tx.Diamonds.eight_checked' depends on axioms: [propext] -/
#guard_msgs in #print axioms Diamonds.eight_checked

/-- info: 'Tarn.Tx.Diamonds.eight_runs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Diamonds.eight_runs

/-- info: 'Tarn.Tx.withdraw_normalized' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms withdraw_normalized

/-- info: 'Tarn.Tx.Legacy.withdraw_normalized' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Legacy.withdraw_normalized

/-- info: 'Tarn.Tx.Legacy.balanceDelta_normalized' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Legacy.balanceDelta_normalized

/-- info: 'Tarn.Tx.batchCall_normalized' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms batchCall_normalized

/-- info: 'Tarn.Tx.Legacy.batchCall_normalized' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Legacy.batchCall_normalized

/-- info: 'Tarn.Tx.balanceDelta_modes' depends on axioms: [propext] -/
#guard_msgs in #print axioms balanceDelta_modes

/-- info: 'Tarn.Tx.Test.reject_stale_join' depends on axioms: [propext] -/
#guard_msgs in #print axioms Test.reject_stale_join

/-- info: 'Tarn.Tx.Test.reject_missing_event' depends on axioms: [propext] -/
#guard_msgs in #print axioms Test.reject_missing_event

/-- info: 'Tarn.Tx.Test.reject_loop_mutations' depends on axioms: [propext] -/
#guard_msgs in #print axioms Test.reject_loop_mutations

/-- info: 'Tarn.Tx.Test.reject_immediate_dest' depends on axioms: [propext] -/
#guard_msgs in #print axioms Test.reject_immediate_dest

/-- info: 'Tarn.Tx.Test.mixed_checked' depends on axioms: [propext] -/
#guard_msgs in #print axioms Test.mixed_checked

/-- info: 'Tarn.Tx.Test.mixed_runs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Test.mixed_runs

/-- info: 'Tarn.Tx.logs_append_only' depends on axioms: [propext] -/
#guard_msgs in #print axioms logs_append_only

/-- info: 'Tarn.Tx.call_logs_prefix' depends on axioms: [propext] -/
#guard_msgs in #print axioms call_logs_prefix

/-- info: 'Tarn.Tx.Test.reject_call_operands' depends on axioms: [propext] -/
#guard_msgs in #print axioms Test.reject_call_operands

/-- info: 'Tarn.Tx.call_final_logs' depends on axioms: [propext] -/
#guard_msgs in #print axioms call_final_logs
