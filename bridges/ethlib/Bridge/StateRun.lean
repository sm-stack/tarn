/- Closed frame refinement and failure isolation. These theorems start
   after message setup and do not model transaction validation. -/
import Bridge.Closed
import Bridge

namespace Osaka.Tx
open EthLib.Base EthLib.Execution.Evm Tarn.TxProto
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

def Agree (a : Address) (z : Frame) : Run → Prop
  | .pure ws t => SameOutcome (.returns ws) z ∧ World a t z.state z.substate
  | .raw bs t => SameOutcome (.raw bs) z ∧ World a t z.state z.substate
  | .reverts bs => SameOutcome (.reverts bs) z
  | .halts => z.error ≠ none
  | _ => False

-- No open CALL. RETURNDATASIZE needs the actual length to fit in a word.
def Supported (root result : Frame) : Prop :=
  ∀ ⦃e⦄, Visit root result e result → e.running = true →
    ∀ op, extension (Tarn.drop e.pc (bytes e.code)) = some op →
      (∃ tag, localOp op = some tag) ∧ (op = .retSize → e.returnData.size < W)

-- keepReads can deliver an exceptional halt as a successful step.
def Funded (root result : Frame) :=
  Paid root result ∧ ∀ ⦃e f⦄, Visit root result e result → e.running = true →
    decode (Tarn.drop e.pc (bytes e.code)) = none →
    EthLib.Execution.Evm.step .fusaka e = .ok (.next f) → f.error = none

theorem base {i : Instr} {n : Nat} (hi : i ≠ .staticcall)
    (dec : decode (Tarn.drop e.pc (bytes e.code)) = some (i,n)) :
    TxProto.step cd (bytes e.code) (state e s) =
    liftStep s (bytes e.returnData) (execI cd.toCall (bytes e.code) i (e.pc+n) (view e)) := by
  simp only [TxProto.step,fetch,decodeAt,view,dec,TxProto.execute,baseStep,baseRet]
  split <;> first | contradiction | (split <;> first | contradiction | rfl)

theorem segment_agrees (matchingEnv : Matching cd.chain root result mode)
    (supported : Supported root result)
    (paid : mode = true → Funded root result)
    (guarded : mode = false → Discipline root result)
    (goal : mode = true ∨ result.error = none)
    (fuel : Nat) {out : Run} (h : Rel cd (state e s) e)
    (vis : Visit root result e result) (loop : RunsFrame e result)
    (model : segment cd (bytes e.code) fuel (state e s) = some (.done out)) :
    Agree e.message.currentTarget result out := by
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
          (run : segment cd (bytes e.code) fuel (state f s') = some (.done out)) :
          Agree e.message.currentTarget result out := by
        rw [← msg]
        rw [← code] at run
        exact ih next (.next vis live hs tail) tail run
      cases dec : decode (Tarn.drop e.pc (bytes e.code)) with
      | none =>
        rw [segment,TxProto.step] at model
        cases ext : extension (Tarn.drop e.pc (bytes e.code)) with
        | none => simp [view,fetch,decodeAt,dec,ext] at model
        | some op =>
          obtain ⟨⟨tag,ht⟩,bound⟩ := supported vis live op ext
          obtain ⟨run,sim,eq⟩ := extension_step ext ht
          rw [eq] at hs
          cases hr : run e with
          | error => rw [hr] at hs; cases hs
          | ok b =>
            rw [hr] at hs; cases hs
            have clean : f.running = false → f.error = none := by
              intro running
              rcases goal with exactMode | success
              · exact (paid exactMode).2 vis live dec (eq.trans (by rw [hr]; rfl))
              · rwa [stopped tail running] at success
            obtain ⟨s',action,next,code,msg⟩ := sim h hr bound (by
              rintro ⟨_,_,he⟩
              subst f
              cases clean rfl)
            have pc : (view e).pc = e.pc := rfl
            simp only [fetch,decodeAt,pc,dec,ext,Option.map_some,action] at model
            exact go next code msg model
      | some pair =>
        obtain ⟨i,n⟩ := pair
        cases single_step rel env (fun eq => acc _ rfl n (eq ▸ dec)) dec hs with
        | call hi hn hc _ _ =>
          subst i n
          cases mode with
          | true => exact False.elim (((paid rfl).1 vis live).2.2 dec f hc)
          | false => exact False.elim (no_direct_success (guarded rfl) vis live dec hc tail
              (goal.resolve_left (by decide)))
        | localStep eq effect hi =>
          cases eq
          rw [segment,base hi dec] at model
          generalize hx : execI cd.toCall (bytes e.code) i (e.pc+n) (view e) = action at effect model
          cases effect with
          | done hout keep =>
            cases model
            rw [stopped tail hout.halted]
            have w := World.move (e := e) (f := f) h.world (congrArg Prod.fst keep)
            rename_i o
            cases o <;> first | exact ⟨hout,w⟩ | exact hout
          | next nextRel code msg keep =>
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
        | none => simp [segment,TxProto.step,view,fetch,decodeAt,dec,ext] at model
        | some op =>
          obtain ⟨⟨tag,ht⟩,_⟩ := supported vis live op ext
          obtain ⟨run,_,eq⟩ := extension_step ext ht
          rw [eq] at hs
          cases hr : run e <;> rw [hr] at hs <;> cases hs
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
          have cont := closed_child (cd := cd) (s := s) rel p body target (fuel := fuel) (out := out) (by
            intro hp y childModel
            simp only [Target, hp] at target
            obtain ⟨sub, subLoop, err, output, kept⟩ := child_loop body (by rw [p.target]; rfl) p.zero target.1
            have subRel : StateRel fresh (initial c msg) := start_rel ..
            change exec _ _ _ fresh = some y at childModel
            rw [target.2, subRel.machine] at childModel
            have same := simulate_effects matchingEnv (fun hm => (paid hm).1) guarded fuel
              (cd := a.input e cd.chain) rfl (input_matches rel env p)
              (subRel.machine ▸ subRel) (.enter vis live hs body target.1 subLoop err output)
              subLoop (by rwa [← err]) childModel
            exact ⟨err.trans same.1.error, (congrArg bytes output).trans same.1.output,
              kept same.2⟩) dec model
          obtain ⟨nextRel,code,message⟩ := resume_sim rel p back
          obtain ⟨cont,safe⟩ := cont
          obtain ⟨keep,ret⟩ := resume_effects p back safe
          have w := World.move (e := e) (f := f) h.world keep
          rw [← message] at w ⊢
          rw [nextRel.machine,← code,← ret] at cont
          exact ih (s := s) ⟨(show StateRel (view f) f from nextRel.machine ▸ nextRel),h.env.move message,w,rfl⟩
            (.resume vis live hs body back tail) tail cont

end Osaka.Tx

namespace Osaka.Tx
open EthLib.Base EthLib.Execution.Evm EthLib.Execution.State Tarn.TxProto
open Tarn hiding Address U256 Bytes32

variable {cd : TxCall} {s : Own} {msg : Msg} {t : TransactionState} {u : Substate}
  {g : Nat} {z : Frame} {code : List Nat} {out : Run}

def Closed : Run → Prop
  | .calls .. | .asks .. => False
  | _ => True

structure Execution (cd : TxCall) (s : Own) (code : List Nat) (msg : Msg)
    (t : TransactionState) (u : Substate) (g : Nat) (z : Frame) (mode : Bool) : Prop where
  bytesEq : code = bytes msg.code
  env : Env cd (start msg t u g)
  world : World msg.currentTarget s t u
  eth : Executes msg t u g z
  matchingEnv : Matching cd.chain (start msg t u g) z mode
  supported : Supported (start msg t u g) z

theorem lift_segment {mode : Bool} (ex : Execution cd s code msg t u g z mode)
    (model : TxProto.Runs cd s code out) (closed : Closed out)
    (paid : mode = true → Funded (start msg t u g) z)
    (guarded : mode = false → Discipline (start msg t u g) z)
    (goal : mode = true ∨ z.error = none) :
    Agree msg.currentTarget z out := by
  have init : StateRel fresh (start msg t u g) := start_rel ..
  have rel : Rel cd (state (start msg t u g) s) (start msg t u g) :=
    ⟨(show StateRel (view _) _ from init.machine ▸ init),ex.env,ex.world,rfl⟩
  obtain ⟨fuel,run⟩ : ∃ n, segment cd code n ⟨fresh,s,[]⟩ = some (.done out) := by
    cases out <;> first | exact model | cases closed
  rw [ex.bytesEq,init.machine] at run
  exact segment_agrees ex.matchingEnv ex.supported paid guarded goal fuel rel .start
    ⟨g,Nat.le_refl g,ex.eth⟩ run

theorem runs_refines_ethlib_fusaka (ex : Execution cd s code msg t u g z true)
    (model : TxProto.Runs cd s code out) (closed : Closed out)
    (paid : Funded (start msg t u g) z) : Agree msg.currentTarget z out :=
  lift_segment ex model closed (fun _ => paid) (by intro h; cases h) (.inl rfl)

theorem no_oog_forgery_under_arbitrary_gas (ex : Execution cd s code msg t u g z false)
    (model : TxProto.Runs cd s code out) (closed : Closed out)
    (guarded : Discipline (start msg t u g) z) (success : z.error = none) :
    Agree msg.currentTarget z out :=
  lift_segment ex model closed (by intro h; cases h) (fun _ => guarded) (.inr success)

theorem halt_rejected (ex : Execution cd s code msg t u g z false)
    (model : TxProto.Runs cd s code .halts) (guarded : Discipline (start msg t u g) z) :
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
open EthLib.Execution.Evm EthLib.Execution.State Tarn.TxProto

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

def Protected : Tarn.TxProto.Op → Prop
  | .sstore | .tstore | .log _ => True
  | _ => False

theorem static_halt {cd : TxCall} {code : List Nat} {m : Tarn.TxProto.State}
    {pc : Nat} {op : Tarn.TxProto.Op} (static : cd.static = true) (write : Protected op)
    (args : Tarn.TxProto.execute cd code m pc op ≠ .stuck) :
    Tarn.TxProto.execute cd code m pc op = .exit (.done .halts) := by
  cases op <;> try cases write
  all_goals
    rcases hs : m.stack with _ | ⟨x,_ | ⟨y,st⟩⟩ <;>
      simp only [Tarn.TxProto.execute,hs,protect,static,ite_true] at args ⊢
  all_goals first | contradiction | (split at args <;> first | contradiction | rfl)

theorem static_no_commit {e z : Frame} {cd : TxCall} {s : Own}
    {op : Tarn.TxProto.Op} {tag : Opcode} (h : Rel cd (state e s) e)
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
    obtain ⟨_,ha,_⟩ := sim h hr bound bad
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
