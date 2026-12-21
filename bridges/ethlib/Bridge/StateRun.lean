/- Frame refinement and failure isolation. A run may ask for the gas left.
   Every other question is outside `Closed`. These theorems start after
   message setup and do not model transaction validation. -/
import Bridge.Closed
import Bridge

namespace Osaka.Tx
open EthLib.Base EthLib.Execution.Evm Tarn.Tx
open Tarn hiding Address U256 Bytes32

variable {cd : TxCall} {s : Own} {e f z root result : Frame} {mode : Bool}

theorem World.move {a : Address} (h : World a s e.state e.substate)
    (eq : effects f = effects e) : World a s f.state f.substate := by
  simp only [effects,Prod.mk.injEq] at eq
  obtain ⟨hp,hw,hc,ht,ha,hl⟩ := eq
  open EthLib.Execution.State in
    refine ⟨?_,?_,?_,?_⟩
    · simpa only [TransactionState.getStorage,hp,hw,hc] using h.slot
    · simpa only [TransactionState.getTransientStorage,ht] using h.temp
    · simpa only [TransactionState.getAccount,TransactionState.getAccountOptional,hp,ha] using h.balance
    · rw [hl]; exact h.logs

/-- Steps of one frame. A child it called appears as one step. -/
inductive Path : Frame → Frame → Prop where
  | refl {e : Frame} : Path e e
  | next {e f z : Frame} (live : e.running = true)
      (hs : EthLib.Execution.Evm.step .fusaka e = .ok (.next f)) (tail : Path f z) : Path e z
  | child {e c child f z : Frame} {msg k} (live : e.running = true)
      (hs : EthLib.Execution.Evm.step .fusaka e = .ok (.child c msg k))
      (body : ChildRun c msg child) (back : k child = .ok f) (tail : Path f z) : Path e z

theorem Path.trans {a b c : Frame} (h : Path a b) (g : Path b c) : Path a c := by
  induction h with
  | refl => exact g
  | next live hs _ ih => exact .next live hs (ih g)
  | child live hs body back _ ih => exact .child live hs body back (ih g)

/-- The step from `e` to `f` answers `q`. A question gets its case here
    with the proof of its step. Without one it has no answer, so `Agree`
    is false and `Closed` excludes it. -/
def Answered (e f : Frame) : (q : Question) → q.Answer → Prop
  | .gas, g => extension (Tarn.drop e.pc (bytes e.code)) = some .gas ∧
      EthLib.Execution.Evm.step .fusaka e = .ok (.next f) ∧ g = f.gas
  | _, _ => False

/-- The run from `e` to its last frame `z` follows the tree. At a question
    it passes a frame whose account is `s`, takes EthLib's answer there and
    follows that branch of the tree from the next frame on. -/
def Agree (e z : Frame) : Run → Prop
  | .pure ws t => SameOutcome (.returns ws) z ∧ World e.message.currentTarget t z.state z.substate
  | .raw bs t => SameOutcome (.raw bs) z ∧ World e.message.currentTarget t z.state z.substate
  | .reverts bs => SameOutcome (.reverts bs) z
  | .halts => z.error ≠ none
  | .destroys .. => False
  | .ask q s k => ∃ a f ans, Path e a ∧ World e.message.currentTarget s a.state a.substate ∧
      Answered a f q ans ∧ f.message = e.message ∧ Agree f z (k ans)

theorem Agree.before {out : Run} (path : Path e f) (msg : f.message = e.message)
    (h : Agree f z out) : Agree e z out := by
  cases out <;> simp only [Agree,msg] at h ⊢ <;> try exact h
  obtain ⟨a,g,ans,tail,rest⟩ := h
  exact ⟨a,g,ans,path.trans tail,rest⟩

-- An opcode with a proved step. No open CALL.
def Stepped (op : Tarn.Tx.Op) : Prop := op = .gas ∨ ∃ tag, localOp op = some tag

-- RETURNDATASIZE needs the actual length to fit in a word.
def Supported (root result : Frame) : Prop :=
  ∀ ⦃e⦄, Visit root result e result → e.running = true →
    ∀ op, extension (Tarn.drop e.pc (bytes e.code)) = some op →
      Stepped op ∧ (op = .retSize → e.returnData.size < W)

theorem Stepped.no_child {op : Tarn.Tx.Op} (h : Stepped op)
    (ext : extension (Tarn.drop e.pc (bytes e.code)) = some op) {c msg k} :
    EthLib.Execution.Evm.step .fusaka e ≠ .ok (.child c msg k) := by
  intro hs
  rcases h with rfl | ⟨tag,ht⟩
  · rw [gas_dispatch ext] at hs
    cases hr : readGas e <;> rw [hr] at hs <;> cases hs
  · obtain ⟨run,_,eq⟩ := extension_step ext ht
    rw [eq] at hs
    cases hr : run e <;> rw [hr] at hs <;> cases hs

-- keepReads can deliver an exceptional halt as a successful step.
def Funded (root result : Frame) :=
  Paid root result ∧ ∀ ⦃e f⦄, Visit root result e result → e.running = true →
    decode (Tarn.drop e.pc (bytes e.code)) = none →
    EthLib.Execution.Evm.step .fusaka e = .ok (.next f) → f.error = none

-- Stuck only at an EXTCODECOPY of an account without code.
theorem base {i : Instr} {n : Nat} (hi : i ≠ .staticcall)
    (dec : decode (Tarn.drop e.pc (bytes e.code)) = some (i,n)) :
    Tarn.Tx.step cd (bytes e.code) (state e s) = .stuck ∨
    Tarn.Tx.step cd (bytes e.code) (state e s) =
    liftStep s (bytes e.returnData) (execI cd.toCall (bytes e.code) i (e.pc+n) (view e)) := by
  simp only [Tarn.Tx.step,fetch,decodeAt,view,dec,Tarn.Tx.execute,baseStep,baseRet]
  split
  · contradiction
  · split
    · exact .inl rfl
    · exact .inr rfl
  · refine .inr ?_
    split <;> first | contradiction | rfl

/-- What a segment from `e` leaves: the end of the run, or a question with
    its answer and the frame from which the model goes on. -/
def Stops (cd : TxCall) (root e z : Frame) : Boundary → Prop
  | .done out => Agree e z out
  | .ask q s k => ∃ a f ans, Path e a ∧ World e.message.currentTarget s a.state a.substate ∧
      Answered a f q ans ∧ k ans = state f s ∧ Rel cd (state f s) f ∧ f.code = e.code ∧
      f.message = e.message ∧ Visit root z f z ∧ RunsFrame f z

theorem Stops.before {b : Boundary} (path : Path e f) (code : f.code = e.code)
    (msg : f.message = e.message) (h : Stops cd root f z b) : Stops cd root e z b := by
  cases b with
  | done => exact Agree.before path msg h
  | ask =>
    obtain ⟨a,g,ans,tail,w,answered,eq,rel,hc,hm,rest⟩ := h
    exact ⟨a,g,ans,path.trans tail,msg ▸ w,answered,eq,rel,hc.trans code,hm.trans msg,rest⟩

theorem segment_agrees (matchingEnv : Matching cd.chain root result mode)
    (supported : Supported root result)
    (paid : mode = true → Funded root result)
    (guarded : mode = false → Discipline root result)
    (goal : mode = true ∨ result.error = none)
    (fuel : Nat) {b : Boundary} (known : Known b) (h : Rel cd (state e s) e)
    (vis : Visit root result e result) (loop : RunsFrame e result)
    (model : segment cd (bytes e.code) fuel (state e s) = some b) :
    Stops cd root e result b := by
  induction fuel generalizing e s with
  | zero => cases model
  | succ fuel ih =>
    have live := h.base.running
    have rel : StateRel (view e) e := h.base
    have env := h.env.toInputs
    obtain ⟨acc,targets⟩ := matchingEnv vis live goal
    cases unroll loop live with
    | error hs eq =>
      rcases goal with exactMode | success
      · exact False.elim (((paid exactMode).1 vis live).1 _ hs)
      · subst result; cases success
    | resumeError hs body back eq =>
      rcases goal with exactMode | success
      · exact False.elim (((paid exactMode).1 vis live).2.1 hs body back)
      · subst result; cases success
    | @next f hs tail =>
      have go {s' : Own} (next : Rel cd (state f s') f) (code : f.code = e.code)
          (msg : f.message = e.message)
          (run : segment cd (bytes e.code) fuel (state f s') = some b) :
          Stops cd root e result b := by
        rw [← code] at run
        exact .before (.next live hs .refl) code msg (ih next (.next vis live hs tail) tail run)
      cases dec : decode (Tarn.drop e.pc (bytes e.code)) with
      | none =>
        rw [segment] at model
        cases ext : extension (Tarn.drop e.pc (bytes e.code)) with
        | none => simp [Tarn.Tx.step,view,fetch,decodeAt,dec,ext] at model
        | some op =>
          obtain ⟨rfl | ⟨tag,ht⟩,bound⟩ := supported vis live op ext
          · obtain ⟨_,k,eq,ask,ans,next,code,msg⟩ := gas_next h dec ext hs
            cases eq
            rw [ask] at model
            cases model
            exact ⟨e,f,f.gas,.refl,h.world,⟨ext,hs,rfl⟩,ans,next,code,msg,
              .next vis live hs tail,tail⟩
          have clean : op = .sstore → ∀ b, (.next f : Result) = .next b → ¬ Exceptional b := by
            rintro _ b eq ⟨_,_,he⟩
            cases eq
            subst f
            rcases goal with exactMode | success
            · cases (paid exactMode).2 vis live dec hs
            · rw [stopped tail rfl] at success
              cases success
          obtain ⟨_,eq,s',action,next,code,msg⟩ := extension_next h dec ext ht bound clean hs
          cases eq
          rw [action] at model
          exact go next code msg model
      | some pair =>
        obtain ⟨i,n⟩ := pair
        rcases next_effects rel env (fun eq => acc _ rfl n (eq ▸ dec)) dec hs with
          ⟨rfl,rfl,hc⟩ | ⟨hi,effect,keep⟩
        · cases mode with
          | true => exact False.elim (((paid rfl).1 vis live).2.2 dec f hc)
          | false => exact False.elim (no_direct_success (guarded rfl) vis live dec hc tail
              (goal.resolve_left (by decide)))
        rw [segment] at model
        rcases base (cd := cd) (s := s) hi dec with stuck | eq
        · rw [stuck] at model; cases model
        rw [eq] at model
        generalize hx : execI cd.toCall (bytes e.code) i (e.pc+n) (view e) = action at effect model
        cases effect with
        | done hout =>
          cases model
          rw [stopped tail hout.halted]
          have w := World.move (e := e) (f := f) h.world (congrArg Prod.fst keep)
          rename_i o
          cases o <;> first | exact ⟨hout,w⟩ | exact hout
        | next nextRel code msg =>
          have w := World.move (e := e) (f := f) h.world (congrArg Prod.fst keep)
          rw [← msg] at w
          have ret : f.returnData = e.returnData := congrArg Prod.snd keep
          have rel' : StateRel (view f) f := nextRel.machine ▸ nextRel
          apply go (s' := s) ⟨rel',h.env.move msg,w,rfl⟩ code msg
          simp only [liftStep,nextRel.machine,← ret] at model
          exact model
    | @child c msg k child f hs body back tail =>
      cases dec : decode (Tarn.drop e.pc (bytes e.code)) with
      | none =>
        cases ext : extension (Tarn.drop e.pc (bytes e.code)) with
        | none => simp [segment,Tarn.Tx.step,view,fetch,decodeAt,dec,ext] at model
        | some op =>
          exact absurd hs ((supported vis live op ext).1.no_child ext)
      | some pair =>
        obtain ⟨i,n⟩ := pair
        cases single_step rel env (fun eq => acc _ rfl n (eq ▸ dec)) dec hs with
        | localStep eq _ => cases eq
        | call hi hn hc prep _ =>
          subst i n
          obtain ⟨a,p⟩ := prep rfl
          have subGoal : mode = true ∨ child.error = none := by
            cases mode with
            | true => exact .inl rfl
            | false => exact .inr (child_success (guarded rfl) vis live dec hc p body back tail
                (goal.resolve_left (by decide)))
          have target := targets dec hc p body subGoal
          have cont := closed_child (cd := cd) (s := s) rel p body target (fuel := fuel) (by
            intro hp y childModel
            simp only [Target, hp] at target
            obtain ⟨sub, subLoop, err, output, kept⟩ := child_loop_effects body (by rw [p.target]; rfl) p.zero target.1
            have subRel : StateRel fresh (initial c msg) := start_rel ..
            change exec _ _ _ fresh = some y at childModel
            rw [target.2, subRel.machine] at childModel
            have same := simulate_effects matchingEnv (fun hm => (paid hm).1) guarded fuel
              (cd := a.input e cd.chain) rfl (input_matches rel env p)
              (subRel.machine ▸ subRel) (.enter vis live hs body target.1 subLoop err output)
              subLoop (by rwa [← err]) childModel
            exact ⟨err.trans same.1.error, (congrArg bytes output).trans same.1.output,
              kept same.2⟩) known dec model
          obtain ⟨nextRel,code,message⟩ := resume_sim rel p back
          obtain ⟨cont,safe⟩ := cont
          obtain ⟨keep,ret⟩ := resume_effects hc p back safe
          have w := World.move (e := e) (f := f) h.world keep
          rw [← message] at w
          rw [nextRel.machine,← code,← ret] at cont
          refine .before (.child live hs body back .refl) code message ?_
          exact ih (s := s) ⟨(show StateRel (view f) f from nextRel.machine ▸ nextRel),h.env.move message,w,rfl⟩
            (.resume vis live hs body back tail) tail cont

end Osaka.Tx

namespace Osaka.Tx
open EthLib.Base EthLib.Execution.Evm EthLib.Execution.State Tarn.Tx
open Tarn hiding Address U256 Bytes32

variable {cd : TxCall} {s : Own} {msg : Msg} {t : TransactionState} {u : Substate}
  {g : Nat} {z : Frame} {code : List Nat} {out : Run}

/-- No other account takes part in the run, whatever the gas left is. -/
def Closed : Run → Prop
  | .ask .gas _ k => ∀ g, Closed (k g)
  | .ask .. | .destroys .. => False
  | _ => True

variable {root result e : Frame}

theorem from_agrees {mode : Bool} (matchingEnv : Matching cd.chain root result mode)
    (supported : Supported root result)
    (paid : mode = true → Funded root result)
    (guarded : mode = false → Discipline root result)
    (goal : mode = true ∨ result.error = none)
    (closed : Closed out) (h : Rel cd (state e s) e)
    (vis : Visit root result e result) (loop : RunsFrame e result)
    (model : From cd (bytes e.code) (state e s) out) : Agree e result out := by
  induction out generalizing e s with
  | ask q own next ih =>
    cases q with
    | gas =>
      rw [From] at model
      obtain ⟨fuel,k,run,rest⟩ := model
      obtain ⟨a,f,ans,path,w,answered,eq,rel,code,msg,vis,tail⟩ :=
        segment_agrees matchingEnv supported paid guarded goal fuel (by trivial) h vis loop run
      exact ⟨a,f,ans,path,w,answered,msg,ih ans (closed ans) rel vis tail (code ▸ eq ▸ rest ans)⟩
    | _ => cases closed
  | destroys => cases closed
  | _ =>
    rw [From] at model
    obtain ⟨fuel,run⟩ := model
    exact segment_agrees matchingEnv supported paid guarded goal fuel (by trivial) h vis loop run

structure Execution (cd : TxCall) (s : Own) (code : List Nat) (msg : Msg)
    (t : TransactionState) (u : Substate) (g : Nat) (z : Frame) (mode : Bool) : Prop where
  bytesEq : code = bytes msg.code
  env : Env cd (start msg t u g)
  world : World msg.currentTarget s t u
  eth : Executes msg t u g z
  matchingEnv : Matching cd.chain (start msg t u g) z mode
  supported : Supported (start msg t u g) z

theorem lift_segment {mode : Bool} (ex : Execution cd s code msg t u g z mode)
    (model : Tarn.Tx.Runs cd s code out) (closed : Closed out)
    (paid : mode = true → Funded (start msg t u g) z)
    (guarded : mode = false → Discipline (start msg t u g) z)
    (goal : mode = true ∨ z.error = none) :
    Agree (start msg t u g) z out := by
  have init : StateRel fresh (start msg t u g) := start_rel ..
  have rel : Rel cd (state (start msg t u g) s) (start msg t u g) :=
    ⟨(show StateRel (view _) _ from init.machine ▸ init),ex.env,ex.world,rfl⟩
  change From cd code ⟨fresh,s,[]⟩ out at model
  rw [ex.bytesEq,init.machine] at model
  exact from_agrees ex.matchingEnv ex.supported paid guarded goal closed rel .start
    ⟨g,Nat.le_refl g,ex.eth⟩ model

theorem runs_refines_ethlib_fusaka (ex : Execution cd s code msg t u g z true)
    (model : Tarn.Tx.Runs cd s code out) (closed : Closed out)
    (paid : Funded (start msg t u g) z) : Agree (start msg t u g) z out :=
  lift_segment ex model closed (fun _ => paid) (by intro h; cases h) (.inl rfl)

theorem no_oog_forgery_under_arbitrary_gas (ex : Execution cd s code msg t u g z false)
    (model : Tarn.Tx.Runs cd s code out) (closed : Closed out)
    (guarded : Discipline (start msg t u g) z) (success : z.error = none) :
    Agree (start msg t u g) z out :=
  lift_segment ex model closed (by intro h; cases h) (fun _ => guarded) (.inr success)

theorem halt_rejected (ex : Execution cd s code msg t u g z false)
    (model : Tarn.Tx.Runs cd s code .halts) (guarded : Discipline (start msg t u g) z) :
    z.error ≠ none := fun ok =>
  no_oog_forgery_under_arbitrary_gas ex model trivial guarded ok ok

-- The raw failed frame can still contain tentative writes and logs.
def NoCommit (before : TransactionState) (parent : Frame) (failed : Frame) : Prop :=
  let after := incorporateChild .fusaka parent (rollbackOnError before failed)
  after.state.storageWrites = before.storageWrites ∧
  after.state.storageClears = before.storageClears ∧
  after.state.accountWrites = before.accountWrites ∧
  after.state.transientStorage = before.transientStorage ∧
  after.substate.logs = parent.substate.logs

theorem rollback (parent : Frame) (before : TransactionState) (bad : z.error ≠ none) :
    NoCommit before parent z := by
  cases he : z.error with
  | none => contradiction
  | some err => simp [NoCommit,rollbackOnError,he,incorporateChild,TransactionState.restoreTxState]

theorem zero_status_no_commit {root result e f : Frame}
    (guarded : Discipline root result) (vis : Visit root result e z)
    (live : e.running = true) (dec : AtCall e) (after : AfterCall e f)
    (tail : RunsFrame f z) (zero : f.stack.val.head? = some 0)
    (parent : Frame) (before : TransactionState) :
    NoCommit before parent z :=
  rollback parent before (guarded vis live dec after tail zero)

end Osaka.Tx

namespace Osaka.Tx
open EthLib.Execution.Evm EthLib.Execution.State Tarn.Tx

theorem child_oog_no_commit {root result e z c child f : Frame} {msg : Msg}
    {a : Args} {k : Resume} (guarded : Discipline root result)
    (vis : Visit root result e z) (live : e.running = true) (dec : AtCall e)
    (hc : callStep .staticcall e = .ok (.child c msg k)) (p : Prepared e c msg k a)
    (body : ChildRun c msg child) (oog : child.error = some .outOfGas)
    (back : k child = .ok f) (tail : RunsFrame f z)
    (parent : Frame) (before : TransactionState) :
    NoCommit before parent z :=
  zero_status_no_commit guarded vis live dec (.resumed hc body back) tail
    (failed_resume p back (by rw [oog]; simp)) parent before

def Protected : Tarn.Tx.Op → Prop
  | .sstore | .tstore | .log _ => True
  | _ => False

theorem static_halt {cd : TxCall} {code : List Nat} {m : Tarn.Tx.State}
    {pc : Nat} {op : Tarn.Tx.Op} (static : cd.static = true) (write : Protected op)
    (args : Tarn.Tx.execute cd code m pc op ≠ .stuck) :
    Tarn.Tx.execute cd code m pc op = .exit (.done .halts) := by
  cases op <;> try cases write
  all_goals
    rcases hs : m.stack with _ | ⟨x,_ | ⟨y,st⟩⟩ <;>
      simp only [Tarn.Tx.execute,hs,protect,static,ite_true] at args ⊢
  all_goals first | contradiction | (split at args <;> first | contradiction | rfl)

theorem static_no_commit {e z : Frame} {cd : TxCall} {s : Own}
    {op : Tarn.Tx.Op} {tag : Opcode} (h : Rel cd (state e s) e)
    (static : cd.static = true) (write : Protected op)
    (dec : extension (Tarn.drop e.pc (bytes e.code)) = some op) (supported : localOp op = some tag)
    (loop : RunsFrame e z) (parent : Frame) (before : TransactionState) :
    Exceptional z ∧ NoCommit before parent z := by
  suffices bad : Exceptional z from ⟨bad,rollback parent before bad.failed⟩
  obtain ⟨run,sim,eq⟩ := extension_step dec supported
  have reject (f : Frame) (hr : run e = .ok f) (tail : RunsFrame f z) : Exceptional z := by
    by_cases bad : Exceptional f
    · obtain ⟨_,_,rfl⟩ := bad
      rw [stopped tail rfl]; exact ⟨_,_,rfl⟩
    exfalso
    have bound : op = .retSize → e.returnData.size < Tarn.W := by
      intro he; subst op; cases write
    obtain ⟨_,ha,_⟩ := sim h hr bound (fun _ => bad)
    have halt := static_halt (code := bytes e.code) (m := state e s) (pc := e.pc+1) static write (fun stuck => by rw [ha] at stuck; cases stuck)
    rw [ha] at halt
    cases halt
  cases unroll loop h.base.running with
  | error _ he => exact ⟨_,_,he⟩
  | next hs tail =>
    rw [eq] at hs
    cases hr : run e <;> rw [hr] at hs <;> cases hs
    exact reject _ hr tail
  | child hs | resumeError hs =>
    rw [eq] at hs
    cases hr : run e <;> rw [hr] at hs <;> cases hs

end Osaka.Tx
