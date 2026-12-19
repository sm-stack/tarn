/- Positive and negative runs of the prototype checker. The mutants
   deliberately retain valid jump destinations and balanced stacks. -/
import Tarn.TxProto.Statements
import Tarn.TxProto.Spec
import Tarn.TxProto.Lift

namespace Tarn.TxProto.Test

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
def query : List Nat := [0x5f,0x5f,0x5f,0x5f,0x60,32,0x5f,0x19,0xfa,0x50]
-- Replace NOT with JUMPDEST, preserving PUSH0 as the gas operand.
-- A second mutant supplies an out-of-range address with valid gas.
def zeroGas := invoke.set 8 0x5b
def zeroAskGas := query.set 7 0x5b
def largeTarget := invoke.take 5 ++ [0x74,1] ++ List.replicate 20 0 ++ invoke.drop 7

theorem reject_call_operands :
    let p := Plan.calls .init (.lit 1) (.lit 0) {} .revert .revert
    let q := Plan.asks .init (.lit 32) {} .revert .revert
    check (invoke ++ abortCode) 16 entry p = true ∧
    check (zeroGas ++ abortCode) 16 entry p = false ∧
    check (query ++ abortCode) 16 entry q = true ∧
    check (zeroAskGas ++ abortCode) 16 entry q = false ∧
    check (largeTarget ++ abortCode) 16 entry
      (.calls .init (.lit (2^160)) (.lit 0) {} .revert .revert) = false := by
  decide +kernel

def acrossCall := Plan.write (.write (.calls dirty (.lit 1) (.lit 0) {} known changed))
def acrossAsk := Plan.write (.write (.asks dirty (.lit 32) {} known known))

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
def atCall := Plan.write (.write (.calls dirty (.lit 1) (.lit 0) {} .revert .revert))
def atAsk := Plan.write (.write (.asks dirty (.lit 32) {} .revert .revert))

theorem barriers :
    check (writes ++ invoke ++ abort) 24 entry atCall = true ∧
    check (wrongLock ++ invoke ++ abort) 24 entry atCall = false ∧
    check (writes ++ query ++ abort) 24 entry atAsk = true ∧
    check (wrongLock ++ query ++ abort) 24 entry atAsk = false := by decide +kernel

-- This also discharges the openness side condition, which is separate
-- from reflection because codeAt is part of the call context.
theorem ask_runs (cd : TxCall) (pre : Own) (ho : isOpen cd 32 = true) :
    Runs cd pre (writes ++ query ++ cached)
      (acrossAsk.den (fun _ => .halts) (Env.start cd pre 0)) := by
  refine check_sound ask_preserves.2 _ (Env.start cd pre 0) ?_
  exact ⟨ho, fun _ => trivial, fun _ => trivial⟩

example (cd : TxCall) (pre : Own) (ho : isOpen cd 32 = true) :
    Runs cd pre (query ++ [0x5f,0x5f,0xf3]) ((ask 32 [] >>= fun _ => pure []) cd pre) := by
  have h : check (query ++ [0x5f,0x5f,0xf3]) 16 entry
      (.asks .init (.lit 32) {} (.ret .init none) (.ret .init none)) = true := by decide +kernel
  have run := check_sound h (fun _ => .halts) (Env.start cd pre 0)
    ⟨ho, fun _ => trivial, fun _ => trivial⟩
  simp [Plan.den, Plan.eval, Sym.den, SymStore.den] at run
  exact run

-- STATICCALL resolves both kinds of closed target without an ask.
def closedContext : TxCall :=
  ⟨⟨fun _ => 0, 0, 0, { hash := fun _ => 0, codeAt := fun _ => [0x5f,0x5f,0xf3] }⟩, 0, true, 0,
    ⟨0, 0, 1, 0, 0, 0, 0, 0, 0, 0, fun _ => 0⟩⟩

example (pre : Own) :
    Runs closedContext pre (query ++ [0x5f,0x5f,0xf3]) (.returns [] pre) ∧
    Runs closedContext pre
      [0x5f,0x5f,0x5f,0x5f,0x60,1,0x5f,0x19,0xfa,0x50,0x5f,0x5f,0xf3]
      (.returns [] pre) := by
  exact ⟨⟨16, rfl⟩, ⟨16, rfl⟩⟩

-- Both closed routes retain the complete buffer despite an empty window.
def closedBuffers : TxCall :=
  { closedContext with chain := {
      hash := fun _ => 0
      precompile := fun _ _ => some [7,8]
      codeAt := fun _ => [0x60,3,0x5f,0xfd] } }

def readBuffer := [0x3d,0x5f,0x5f,0x3e,0x3d,0x5f,0xf3]

theorem closed_retained (pre : Own) :
    Runs closedBuffers pre (query ++ readBuffer) (.raw [0,0,0] pre) ∧
    Runs closedBuffers pre
      ([0x5f,0x5f,0x5f,0x5f,0x60,1,0x5f,0x19,0xfa,0x50] ++ readBuffer)
      (.raw [7,8] pre) := by
  exact ⟨⟨20, rfl⟩, ⟨20, rfl⟩⟩

-- Observe reads directly in SSTORE keys and values, before any arithmetic
-- or MSTORE could mask an out-of-range result.
theorem masked_reads (cd : TxCall) (pre : Own) :
    Runs { cd with static := false } pre
      [0x33,0x30,0x55,0x5f,0x5c,0x5f,0x54,0x55,0x5f,0x5f,0xf3]
      (.returns [] (let s := pre.sstore (cd.self % 2^160) (cd.sender % 2^160)
                    s.sstore (s.slot 0 % W) (s.temp 0 % W))) := by
  exact ⟨12, rfl⟩

-- A log topic is observable even if the caller subsequently reverts.
def event (topic : Nat) : List Nat :=
  [0x60,8,0x5f,0x52, 0x5f,0x5f,0x60,topic,0x60,32,0x5f,0xa3]

def logged := SymStore.log .init [.lit 1, .lit 0, .lit 0] (.lit 8)
def eventInput : Input := {mem := .store .empty 0 (.lit 8)}
def logCall := Plan.write (.calls logged (.lit 1) (.lit 0) eventInput .revert .revert)
def logAsk := Plan.write (.asks logged (.lit 32) eventInput .revert .revert)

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
def savedPlan := Plan.calls .init (.lit 1) (.lit 0) {mem := saved}
  (.ret .init (some (.read saved 0))) (.ret (.root 1) (some (.read saved 0)))

theorem saved_across_call :
    check ([0x33,0x54,0x5f,0x52] ++ invoke ++ [0x5f,0x51,0x5f,0x52,0x60,32,0x5f,0xf3])
      28 entry savedPlan = true := by decide +kernel

-- In a two-call sequence the last buffer always has index 2. The
-- storage generation can be 0, 1 or 2 depending on the two success bits.
def twoCalls : Plan :=
  let result := fun g => Plan.ret (.root g)
    (some (.add (.slot g .caller) (.add (.size 2) (.size 1))))
  let second := fun g => Plan.calls (.root g) (.lit 1) (.lit 0) {retId := 1}
    (result g) (result (g+1))
  .calls .init (.lit 1) (.lit 0) {} (second 0) (second 1)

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
      (.calls ⟨1, 0, []⟩ pre fun _ => .reverts []) := by
  unfold Runs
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
    From cd spinCode ⟨⟨3, [n], fun _ => 0⟩, pre, d⟩ (.pure [] pre) := by
  have checked : check spinCode 14 spinHead spinPlan = true := by decide +kernel
  induction n generalizing d with
  | zero =>
    exact check_sound checked spinTail (Env.start cd pre 0 d)
      (by simp [spinPlan, Plan.Ready, Plan.Needs, spinHead, Sym.den, Env.start])
  | succ n ih =>
    have run := check_sound checked spinTail (Env.start cd pre (n+1) d)
      (by simp [spinPlan, Plan.Ready, Plan.Needs, spinHead, Frame.den, Mem.den, Sym.den,
          SymStore.den, Env.start, spinTail,
          Nat.mod_eq_of_lt (show n < W by omega), ih _ (by omega)])
    simpa [spinHead, Frame.den, Sym.den, SymStore.den, Mem.den, Env.start, spinPlan, Plan.den, Plan.eval,
      spinTail] using run

theorem reply_dependent_fuel (cd : TxCall) (pre : Own) :
    Runs cd pre spinCode (.calls ⟨1, 0, []⟩ pre fun
      | .failed _ => .pure [] pre
      | .ok _ world added => .pure [] (pre.afterCall world added)) := by
  let back := fun g => Plan.back
    { pc := 3, stack := [.slot g (.lit 0)], own := .root g, retId := 1 }
  have checked : check spinCode 20 entry (.calls .init (.lit 1) (.lit 0) {} (back 0) (back 1)) =
      true := by decide +kernel
  have run := check_sound checked spinTail (Env.start cd pre 0)
    ⟨fun d => spin cd pre (pre.slot 0 % W) d (Nat.mod_lt _ (by decide)),
     fun d s added => spin cd (pre.afterCall s added) (s.slot 0 % W) d (Nat.mod_lt _ (by decide))⟩
  simp [entry, Frame.den, Mem.den, back, Plan.den, Plan.eval, Sym.den, SymStore.den, spinTail, Env.start,
    Env.success, Env.reply, SymStore.gen, Input.den, bytesAt] at run
  exact run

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
  .link entry 10 (.asks .init (.lit 32) {} .join .join) <|
  .last { pc := query.length, retId := 1 } 24
    (.calls .init (.lit 1) (.lit 0) {retId := 1} (result 0) (result 1))

theorem mixed_checked :
    checkSegments (query ++ [0x3d] ++ invoke ++ [0x3d] ++ finish) mixed = true := by
  tx_check_segments mixed

theorem mixed_runs (cd : TxCall) (pre : Own) (ho : isOpen cd 32 = true) :
    Runs cd pre (query ++ [0x3d] ++ invoke ++ [0x3d] ++ finish)
      (.asks ⟨32, 0, []⟩ pre fun _ d =>
        .calls ⟨1, 0, []⟩ pre fun
          | .failed r => .pure [(r.length + d.length) % W] pre
          | .ok r w added => .pure [(r.length + d.length) % W] (pre.afterCall w added)) := by
  have h := checkSegments_sound mixed_checked (fun _ => .halts) (Env.start cd pre 0)
    ⟨ho, fun _ => ⟨fun _ => trivial, fun _ _ _ => trivial⟩,
         fun _ => ⟨fun _ => trivial, fun _ _ _ => trivial⟩⟩
  simp [mixed, Segments.den, Plan.den, Plan.eval, SymStore.den, SymStore.gen,
    Sym.den, Env.start, Env.reply, Env.success, Input.den, bytesAt] at h
  exact h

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

end Tarn.TxProto.Test

open Tarn.TxProto

/-- info: 'Tarn.TxProto.Test.reply_dependent_fuel' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Test.reply_dependent_fuel

/-- info: 'Tarn.TxProto.Run.bind_assoc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Run.bind_assoc

/-- info: 'Tarn.TxProto.Run.bind_pure' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Run.bind_pure

/-- info: 'Tarn.TxProto.Tx.pure_bind' does not depend on any axioms -/
#guard_msgs in #print axioms Tx.pure_bind

/-- info: 'Tarn.TxProto.Tx.bind_pure' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Tx.bind_pure

/-- info: 'Tarn.TxProto.Tx.bind_assoc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Tx.bind_assoc

/-- info: 'Tarn.TxProto.lawfulTx' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms lawfulTx

/-- info: 'Tarn.TxProto.SymStore.load_den' depends on axioms: [propext] -/
#guard_msgs in #print axioms SymStore.load_den

/-- info: 'Tarn.TxProto.check_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms check_sound

/-- info: 'Tarn.TxProto.transfer_checked' depends on axioms: [propext] -/
#guard_msgs in #print axioms transfer_checked

/-- info: 'Tarn.TxProto.withdraw_checked' depends on axioms: [propext] -/
#guard_msgs in #print axioms withdraw_checked

/-- info: 'Tarn.TxProto.batch_checked' depends on axioms: [propext] -/
#guard_msgs in #print axioms batch_checked

/-- info: 'Tarn.TxProto.transfer_runs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms transfer_runs

/-- info: 'Tarn.TxProto.withdraw_runs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms withdraw_runs

/-- info: 'Tarn.TxProto.loop_calls_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms loop_calls_sound

/-- info: 'Tarn.TxProto.batchCall_runs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms batchCall_runs

/-- info: 'Tarn.TxProto.transfer_modes' depends on axioms: [propext] -/
#guard_msgs in #print axioms transfer_modes

/-- info: 'Tarn.TxProto.withdraw_modes' depends on axioms: [propext] -/
#guard_msgs in #print axioms withdraw_modes

/-- info: 'Tarn.TxProto.batch_modes' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms batch_modes

/-- info: 'Tarn.TxProto.reply_count_modes' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms reply_count_modes

/-- info: 'Tarn.TxProto.withdraw_safe' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms withdraw_safe

/-- info: 'Tarn.TxProto.withdraw_live' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms withdraw_live

/-- info: 'Tarn.TxProto.withdraw_post' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms withdraw_post

/-- info: 'Tarn.TxProto.withdraw_failed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms withdraw_failed

/-- info: 'Tarn.TxProto.Test.reject_missing_lock' depends on axioms: [propext] -/
#guard_msgs in #print axioms Test.reject_missing_lock

/-- info: 'Tarn.TxProto.Test.reject_missing_debit' depends on axioms: [propext] -/
#guard_msgs in #print axioms Test.reject_missing_debit

/-- info: 'Tarn.TxProto.Test.full_withdraw_runs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Test.full_withdraw_runs

/-- info: 'Tarn.TxProto.Test.reject_missing_clear' depends on axioms: [propext] -/
#guard_msgs in #print axioms Test.reject_missing_clear

/-- info: 'Tarn.TxProto.Test.call_invalidates' depends on axioms: [propext] -/
#guard_msgs in #print axioms Test.call_invalidates

/-- info: 'Tarn.TxProto.Test.ask_preserves' depends on axioms: [propext] -/
#guard_msgs in #print axioms Test.ask_preserves

/-- info: 'Tarn.TxProto.Test.barriers' depends on axioms: [propext] -/
#guard_msgs in #print axioms Test.barriers

/-- info: 'Tarn.TxProto.Test.ask_runs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Test.ask_runs

/-- info: 'Tarn.TxProto.Test.log_visible' depends on axioms: [propext] -/
#guard_msgs in #print axioms Test.log_visible

/-- info: 'Tarn.TxProto.Test.static_halts' depends on axioms: [propext] -/
#guard_msgs in #print axioms Test.static_halts

/-- info: 'Tarn.TxProto.lift_exec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms lift_exec

/-- info: 'Tarn.TxProto.lift_runs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms lift_runs

/-- info: 'Tarn.TxProto.transfer_normalized' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms transfer_normalized

/-- info: 'Tarn.TxProto.Legacy.transfer_normalized' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Legacy.transfer_normalized

/-- info: 'Tarn.TxProto.balanceDelta_normalized' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms balanceDelta_normalized

/-- info: 'Tarn.TxProto.balanceDelta_runs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms balanceDelta_runs

/-- info: 'Tarn.TxProto.copy_runs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms copy_runs

/-- info: 'Tarn.TxProto.transfer_conserves' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms transfer_conserves

/-- info: 'Tarn.TxProto.Extends.live' depends on axioms: [propext] -/
#guard_msgs in #print axioms Extends.live

/-- info: 'Tarn.TxProto.delta_checked' depends on axioms: [propext] -/
#guard_msgs in #print axioms delta_checked

/-- info: 'Tarn.TxProto.copy_checked' depends on axioms: [propext] -/
#guard_msgs in #print axioms copy_checked

/-- info: 'Tarn.TxProto.Test.reject_stale_delta' depends on axioms: [propext] -/
#guard_msgs in #print axioms Test.reject_stale_delta

/-- info: 'Tarn.TxProto.Test.saved_across_call' depends on axioms: [propext] -/
#guard_msgs in #print axioms Test.saved_across_call

/-- info: 'Tarn.TxProto.Test.closed_retained' depends on axioms: [propext] -/
#guard_msgs in #print axioms Test.closed_retained

/-- info: 'Tarn.TxProto.Test.masked_reads' depends on axioms: [propext] -/
#guard_msgs in #print axioms Test.masked_reads

/-- info: 'Tarn.TxProto.Test.independent_indices' depends on axioms: [propext] -/
#guard_msgs in #print axioms Test.independent_indices

/-- info: 'Tarn.TxProto.checkAt_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms checkAt_sound

/-- info: 'Tarn.TxProto.checkSegments_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms checkSegments_sound

/-- info: 'Tarn.TxProto.delta_segments_checked' depends on axioms: [propext] -/
#guard_msgs in #print axioms delta_segments_checked

/-- info: 'Tarn.TxProto.Relay.dispatch_checked' depends on axioms: [propext] -/
#guard_msgs in #print axioms Relay.dispatch_checked

/-- info: 'Tarn.TxProto.Relay.loop_checked' depends on axioms: [propext] -/
#guard_msgs in #print axioms Relay.loop_checked

/-- info: 'Tarn.TxProto.Relay.notifications_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Relay.notifications_sound

/-- info: 'Tarn.TxProto.Relay.relay_runs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Relay.relay_runs

/-- info: 'Tarn.TxProto.Diamonds.fork_counts' depends on axioms: [propext] -/
#guard_msgs in #print axioms Diamonds.fork_counts

/-- info: 'Tarn.TxProto.Diamonds.meaning' depends on axioms: [propext] -/
#guard_msgs in #print axioms Diamonds.meaning

/-- info: 'Tarn.TxProto.Diamonds.eight_checked' depends on axioms: [propext] -/
#guard_msgs in #print axioms Diamonds.eight_checked

/-- info: 'Tarn.TxProto.Diamonds.eight_runs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Diamonds.eight_runs

/-- info: 'Tarn.TxProto.withdraw_normalized' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms withdraw_normalized

/-- info: 'Tarn.TxProto.Legacy.withdraw_normalized' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Legacy.withdraw_normalized

/-- info: 'Tarn.TxProto.Legacy.balanceDelta_normalized' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Legacy.balanceDelta_normalized

/-- info: 'Tarn.TxProto.batchCall_normalized' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms batchCall_normalized

/-- info: 'Tarn.TxProto.Legacy.batchCall_normalized' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Legacy.batchCall_normalized

/-- info: 'Tarn.TxProto.balanceDelta_modes' depends on axioms: [propext] -/
#guard_msgs in #print axioms balanceDelta_modes

/-- info: 'Tarn.TxProto.Test.reject_stale_join' depends on axioms: [propext] -/
#guard_msgs in #print axioms Test.reject_stale_join

/-- info: 'Tarn.TxProto.Test.reject_missing_event' depends on axioms: [propext] -/
#guard_msgs in #print axioms Test.reject_missing_event

/-- info: 'Tarn.TxProto.Test.reject_loop_mutations' depends on axioms: [propext] -/
#guard_msgs in #print axioms Test.reject_loop_mutations

/-- info: 'Tarn.TxProto.Test.reject_immediate_dest' depends on axioms: [propext] -/
#guard_msgs in #print axioms Test.reject_immediate_dest

/-- info: 'Tarn.TxProto.Test.mixed_checked' depends on axioms: [propext] -/
#guard_msgs in #print axioms Test.mixed_checked

/-- info: 'Tarn.TxProto.Test.mixed_runs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Test.mixed_runs

/-- info: 'Tarn.TxProto.logs_append_only' depends on axioms: [propext] -/
#guard_msgs in #print axioms logs_append_only

/-- info: 'Tarn.TxProto.call_logs_prefix' depends on axioms: [propext] -/
#guard_msgs in #print axioms call_logs_prefix

/-- info: 'Tarn.TxProto.Test.reject_call_operands' depends on axioms: [propext] -/
#guard_msgs in #print axioms Test.reject_call_operands

/-- info: 'Tarn.TxProto.call_final_logs' depends on axioms: [propext] -/
#guard_msgs in #print axioms call_final_logs
