/- A contract with a transient lock and one concrete run of it, in which the
   account it calls calls it back. The run fills every hypothesis of
   `locked_run`, so that theorem is not vacuous. The steps are proved one at
   a time. The contract is no example of how to use a lock: it ignores the
   status of its call, and a second entry returns instead of reverting. -/
import BridgeExamples.StoreExample
import Bridge.Template

namespace Osaka.Tx.LockExample
open EthLib.Base EthLib.Execution.Evm EthLib.Execution.State Tarn.Tx StoreExample Drive
open ReentryExample (other hash otherHash caller)
open Tarn hiding Address U256 Bytes32
open EVM (segment From Boundary)

/-- With transient slot 0 clear: set it, CALL 512 and clear it. -/
def code : List Nat :=
  [0x5f,0x5c,0x60,0x1b,0x57,0x60,1,0x5f,0x5d,0x5f,0x5f,0x5f,0x5f,0x5f,0x61,2,0,0x61,0xff,0xff,0xf1,
   0x5f,0x5f,0x5d,0x5f,0x5f,0xf3,0x5b,0x5f,0x5f,0xf3]

def taken (s : Own) : Own := s.tstore 0 1

/-- The source of `code`, for any call and any state. -/
def entry (cd : TxCall) (s : Own) : Run :=
  if s.temp 0 % W = 0 then
    if cd.static then .halts else .ask (.call 512 0 65535 []) (taken s) fun
      | .ok _ st added => .pure [] (((taken s).afterCall st added).tstore 0 0)
      | .failed _ => .pure [] ((taken s).tstore 0 0)
  else .pure [] s

variable {tail : List Nat}

private theorem go {cd : TxCall} {m m' : EVM.State} {n : Nat} {b : Boundary}
    (h : EVM.step cd (code ++ tail) m = .next m') (rest : segment cd (code ++ tail) n m' = some b) :
    segment cd (code ++ tail) (n+1) m = some b := by
  rw [segment,h]; exact rest

private theorem ends {cd : TxCall} {m : EVM.State} {b : Boundary} (n : Nat)
    (h : EVM.step cd (code ++ tail) m = .exit b) : segment cd (code ++ tail) (n+1) m = some b := by
  rw [segment,h]

private theorem falls {cd : TxCall} {s : Own} {ret : List Nat} (h : s.temp 0 % W = 0) :
    EVM.step cd (code ++ tail) ⟨4,[27,s.temp 0 % W],fun _ => 0,s,ret⟩ = .next ⟨5,[],fun _ => 0,s,ret⟩ :=
  ite_eq_left (t := EVM.Action.next ⟨5,[],fun _ => 0,s,ret⟩)
    (e := if EVM.isDest (code ++ tail) 27 then .next ⟨27,[],fun _ => 0,s,ret⟩ else .stuck) h
private theorem jumps {cd : TxCall} {s : Own} {ret : List Nat} (h : ¬ s.temp 0 % W = 0) :
    EVM.step cd (code ++ tail) ⟨4,[27,s.temp 0 % W],fun _ => 0,s,ret⟩ = .next ⟨27,[],fun _ => 0,s,ret⟩ :=
  (ite_eq_right (t := EVM.Action.next ⟨5,[],fun _ => 0,s,ret⟩)
    (e := if EVM.isDest (code ++ tail) 27 then .next ⟨27,[],fun _ => 0,s,ret⟩ else .stuck) h).trans
      (ite_eq_left rfl)

/-- Bytes behind the code change nothing. They may be immutable words. -/
theorem runs_tail (tail : List Nat) (cd : TxCall) (s : Own) : Runs cd s (code ++ tail) (entry cd s) := by
  unfold entry
  split
  case isFalse taken =>
    exact ⟨8,go rfl (go rfl (go rfl (go (jumps taken) (go (m' := ⟨28,[],_,s,[]⟩) rfl
      (go (m' := ⟨29,[0],_,s,[]⟩) rfl (go (m' := ⟨30,[0,0],_,s,[]⟩) rfl (ends 0 rfl)))))))⟩
  rename_i free
  have start {n : Nat} {b : Boundary}
      (rest : segment cd (code ++ tail) n ⟨8,[0,1],fun _ => 0,s,[]⟩ = some b) :
      segment cd (code ++ tail) (n+6) (EVM.start s) = some b :=
    go rfl (go rfl (go rfl (go (falls free) (go rfl (go rfl rest)))))
  split
  case isTrue static => exact ⟨7,start (ends 0 (ite_eq_left static))⟩
  rename_i dynamic
  have write {m : EVM.State} : (if cd.static then .exit (.done .halts) else .next m) = EVM.Action.next m :=
    ite_eq_right dynamic
  have open_ (m : EVM.State) (st : List Nat) (at_ : m.pc = 20) (hs : m.stack = 65535::512::0::0::0::0::0::st) :
      EVM.step cd (code ++ tail) m = .exit (.ask (.call 512 0 65535 []) m.own fun r => replied 21 st m.mem 0 0 m.own r) := by
    rcases m with ⟨_,_,_,_,_⟩
    cases at_; cases hs
    exact ite_eq_right (c := cd.static = true ∧ 0 < 0) (by simp)
  refine ⟨15,_,start (go write (go rfl (go rfl (go rfl (go rfl (go rfl (go rfl (go rfl (ends 0 (open_ _ [] rfl rfl)))))))))),fun a => ?_⟩
  have closes {own : Own} {b : Nat} {mem : Nat → Nat} {ret : List Nat} :
      segment cd (code ++ tail) 6 ⟨21,[b],mem,own,ret⟩ = some (.done (.pure [] (own.tstore 0 0))) :=
    go (m' := ⟨22,[0,b],_,_,_⟩) rfl (go (m' := ⟨23,[0,0,b],_,_,_⟩) rfl (go write
      (go (m' := ⟨25,[0,b],_,_,_⟩) rfl (go (m' := ⟨26,[0,0,b],_,_,_⟩) rfl (ends 0 rfl)))))
  cases a <;> exact ⟨6,closes⟩

theorem runs (cd : TxCall) (s : Own) : Runs cd s code (entry cd s) := runs_tail [] cd s

/-- A run that finds the lock taken changes nothing. -/
theorem locks : Locks 0 entry where
  plain cd s := by
    unfold entry
    split
    · split
      · trivial
      · exact ⟨rfl,fun a => by cases a <;> trivial⟩
    · trivial
  held cd s one logs := by
    unfold entry
    rw [ite_eq_right (by rw [one]; decide)]
    exact ⟨.refl,logs⟩

/-- No path that commits changes storage or logs. -/
def Kept (s : Own) : Resolved → Prop :=
  Leaves fun t => (∀ k, k < W → t.slot k % W = s.slot k % W) ∧ t.logs = s.logs

/-- The source alone, given that the call respects the lock. -/
theorem kept (cd : TxCall) (s : Own) : (entry cd s).wp (Locked 0) (Kept s) := by
  unfold entry
  split
  case isFalse => exact ⟨fun _ _ => rfl,rfl⟩
  split
  case isTrue => trivial
  intro a answer
  cases a with
  | failed => exact ⟨fun _ _ => rfl,rfl⟩
  | ok d st added =>
    obtain ⟨same,none⟩ := answer rfl st added rfl
    subst none
    exact ⟨same.slot,List.append_nil _⟩

def image : ByteArray := ⟨(code.map UInt8.ofNat).toArray⟩
def msg : Msg := {StoreExample.msg with code := image}
def tx : TransactionState := {ReentryExample.tx with
  codeWrites := ((∅ : Std.ExtTreeMap Hash32 ByteArray).insert hash image).insert otherHash caller}
def cd : TxCall := callOf msg
def root := start msg tx .empty 200000

trail run0 : root [(1,[0],199998), (2,[0],199898), (4,[27,0],199895), (5,[],199885), (7,[1],199882),
  (8,[0,1],199880)]
def e1 := after (put root (8,[0,1],199880))
trail run1 : e1 [(10,[0],199778), (11,[0,0],199776), (12,[0,0,0],199774), (13,[0,0,0,0],199772),
  (14,[0,0,0,0,0],199770), (17,[512,0,0,0,0,0],199767), (20,[65535,512,0,0,0,0,0],199764)]
def asks := put e1 (20,[65535,512,0,0,0,0,0],199764)

def b0 := inside asks
trail run2 : b0 [(1,[0],65533), (2,[0,0],65531), (3,[0,0,0],65529), (4,[0,0,0,0],65527),
  (5,[0,0,0,0,0],65525), (8,[768,0,0,0,0,0],65522), (11,[65535,768,0,0,0,0,0],65519)]
def callsBack := put b0 (11,[65535,768,0,0,0,0,0],65519)

/-- The second entry finds the lock taken. -/
def c0 := inside callsBack
trail run3 : c0 [(1,[0],61934), (2,[1],61834), (4,[27,1],61831), (27,[],61821), (28,[],61820),
  (29,[0],61818), (30,[0,0],61816)]
def c1 := after (put c0 (30,[0,0],61816))

def b1 := back callsBack c1
def e2 := back asks (after b1)trail run4 : e2 [(22,[0,1],194426), (23,[0,0,1],194424)]
def e3 := after (put e2 (23,[0,0,1],194424))
trail run5 : e3 [(25,[0,1],194322), (26,[0,0,1],194320)]
def z := after (put e3 (26,[0,0,1],194320))

/-- What `Outer` asks of each message: one to this account runs `code`. -/
def Known (m : Msg) : Prop := m.currentTarget = msg.currentTarget → code = bytes m.code
instance (m : Msg) : Decidable (Known m) := inferInstanceAs (Decidable (_ → _))

theorem trace : Trace Known root z :=
  run0 (.skip (by decide +kernel) (run1 (.child (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (run2 (.child (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (run3 (.last (by decide +kernel)))
      (.last (by decide +kernel))))
    (run4 (.skip (by decide +kernel) (run5 (.last (by decide +kernel))))))))

theorem succeeds : z.error = none := by decide +kernel

/-- Every hypothesis about the frame and about the messages below it. -/
theorem outer : Outer (fun _ => True) code cd pre msg tx .empty 200000 z where
  toExecution := trace.execution (by decide +kernel) ⟨fun _ => rfl,fun _ => rfl,rfl,rfl⟩
    (.inl (by decide +kernel)) _
  guarded := trace.discipline
  covered := trivial
  faithful sent inner aim := trace.faithful sent inner aim

/-- `locked_run` at this frame. The storage where EthLib ends is the one it
    began with, and no log was added, although the callee called back. -/
theorem unchanged :
    (∀ k : U256, (z.state.getStorage z.message.currentTarget (U256.toBeBytes k)).toNat = 0) ∧
    own z.message.currentTarget z.substate = [] := by
  obtain ⟨x,hx,ended⟩ := locked_run (by decide) (fun cd s _ => runs cd s) locks outer succeeds (kept cd pre)
  have done {t : Own} (h : (∀ k, k < W → t.slot k % W = pre.slot k % W) ∧ t.logs = pre.logs)
      (w : World z.message.currentTarget t z.state z.substate) :
      (∀ k : U256, (z.state.getStorage z.message.currentTarget (U256.toBeBytes k)).toNat = 0) ∧
      own z.message.currentTarget z.substate = [] := by
    refine ⟨fun k => (w.slot k).symm.trans (h.1 _ k.isLt),?_⟩
    have logs := w.logs
    rw [h.2] at logs
    exact List.map_eq_nil_iff.mp logs.symm
  cases x with
  | returns _ t | raw _ t => exact done hx ended.2
  | reverts _ => have bad := ended.error; rw [succeeds] at bad; cases bad
  | halts => exact absurd succeeds ended
  | destroys _ t =>
    obtain ⟨_,left,w,_⟩ := ended
    exact done (t := {t with store := {t.store with balance := left}}) hx w

/-- `Template.locked_sound` for the same code with anything behind it: 0xfa,
    0x3c and JUMPDEST bytes that nothing reaches. The bytecode theorem is
    used only where `codeAt` has the whole code, as for immutables. -/
theorem untouched (tail : List Nat) {b : Address} {c child : Frame} {msg : Msg} (run : ChildRun c msg child)
    (carries : ∀ {c' msg'}, Inner c msg c' msg' → Aimed b c' msg' → Carries (code ++ tail) msg')
    (aim : Aimed b c msg ∨ msg.currentTarget ≠ b) (spares : Spares b msg c.state)
    (taken : (c.state.getTransientStorage b (U256.toBeBytes 0)).toNat = 1) (k : Bytes32) :
    child.state.getStorage b k = c.state.getStorage b k :=
  (Template.locked_sound (ms := []) (receive := none) (miss := entry) (copies := false)
    (fits := fun cd => cd.chain.codeAt (cd.self % 2^160) = code ++ tail) (by decide) nofun nofun locks
    (fun cd s _ => (External.route_miss [] none entry cd (Bool.and_false _) (.inl rfl)).symm ▸ runs_tail tail cd s)
    (fun _ own => own rfl) (.front (by decide +kernel) tail) run carries aim spares taken).1 k

example : Scanned false (code ++ [0x5b,0xfa,0x3c]) := .front (by decide +kernel) _
example : plainCode false (code ++ [0x5b,0xfa,0x3c]) = false := by decide +kernel

private theorem on {e f c : Frame} {m : Msg}
    (h : (good e f,EthLib.Execution.Evm.step .fusaka e) = (true,.ok (.next f))) (rest : Sent f c m) :
    Sent e c m := by
  simp only [Prod.mk.injEq,good,Bool.and_eq_true] at h
  exact .next h.1.1.1 h.2 rest

private theorem over {e c : Frame} {m : Msg} (h : goes e = true) (rest : Sent (after e) c m) : Sent e c m := by
  unfold goes at h
  split at h
  · rename_i f eq
    have same : after e = f := by unfold after; rw [eq]
    exact on (Prod.ext h eq) (same ▸ rest)
  · cases h

private theorem sends_it {e : Frame} (h : calls e = true) :
    Sent e (waits e) (sends e) ∧ Enters (waits e) (sends e) (inside e) := by
  simp only [calls,plain,Bool.and_eq_true,beq_iff_eq,Option.isNone_iff_eq_none] at h
  obtain ⟨⟨⟨live,_⟩,⟨target,value⟩,ordinary⟩,child⟩ := h
  refine ⟨?_,.call target ordinary (.kept (fun move => move.2 value) rfl rfl)⟩
  have hs : EthLib.Execution.Evm.step .fusaka e = .ok (.child (waits e) (sends e) (resumes e)) := by
    unfold waits sends resumes
    split at child
    · rename_i eq; simp only [eq]
    · cases child
  exact .here live hs

/-- The callee did call back: a message to this account is inside of the
    message to the other one. -/
theorem reentered : ∃ c m c' m', Sent root c m ∧ Inner c m c' m' ∧ m.currentTarget = other ∧
    m'.currentTarget = msg.currentTarget := by
  have first := sends_it (e := asks) (by decide +kernel)
  have second := sends_it (e := callsBack) (by decide +kernel)
  refine ⟨waits asks,sends asks,waits callsBack,sends callsBack,?_,.deeper first.2 ?_ .self,by decide +kernel,by decide +kernel⟩
  · exact on run0_0 (on run0_1 (on run0_2 (on run0_3 (on run0_4 (on run0_5 (over (by decide +kernel)
      (on run1_0 (on run1_1 (on run1_2 (on run1_3 (on run1_4 (on run1_5 (on run1_6 first.1)))))))))))))
  · exact on run2_0 (on run2_1 (on run2_2 (on run2_3 (on run2_4 (on run2_5 (on run2_6 second.1))))))

end Osaka.Tx.LockExample
