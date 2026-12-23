/- What the callee of a closed STATICCALL computes. The model runs it by
   every rule of the machine, those the stock decoder lacks included, and
   gives no answer at a question, at a read of its own account or where the
   frame halts. Its frame is static, so a write is a halt. Any answer it
   gives is EthLib's, and the callee leaves no effects. -/
import Bridge.Destroy

namespace Osaka.Tx
open EthLib.Base EthLib.Execution.Evm Tarn.Tx
open Tarn hiding Address U256 Bytes32
open EVM (Action closed blank)

variable {fork : Fork} {Meter : Type} [GasMeter Meter] [LawfulGasMeter Meter] [Exact Meter]
  [Late fork] [Metered fork Meter]

variable {cd : TxCall} {s : Own} {e f z root result : Evm fork Meter} {ch : Chain} {mode : Bool}

theorem World.move {a : Address} (h : World a s e.state e.substate)
    (eq : effects f = effects e) : World a s f.state f.substate := by
  simp only [effects,Prod.mk.injEq] at eq
  obtain ⟨hp,hw,hc,ht,ha,hl⟩ := eq
  open EthLib.Execution.State in
    refine ⟨?_,?_,?_,?_⟩
    · simpa only [TransactionState.getStorage,hp,hw,hc] using h.slot
    · simpa only [TransactionState.getTransientStorage,ht] using h.temp
    · simpa only [TransactionState.getAccount,TransactionState.getAccountOptional,hp,ha] using h.balance
    · unfold own; rw [hl]; exact h.logs

theorem next_silent (hs : EthLib.Execution.Evm.step fork e = .ok (.next f)) (live : f.running = true)
    (o : e.output = .empty) : f.output = .empty := by
  rcases step_cases hs with ⟨_,_,eq,m,_⟩ | ⟨_,_,_,eq,_⟩ <;> cases eq
  exact (m.mute live).2.trans o

theorem back_silent {c child : Evm fork Meter} {msg : Message fork} {k : Resume fork Meter}
    (hs : EthLib.Execution.Evm.step fork e = .ok (.child c msg k)) (back : k child = .ok f)
    (live : f.running = true) (o : e.output = .empty) : f.output = .empty := by
  rcases step_cases hs with ⟨_,_,eq,_⟩ | ⟨_,_,_,eq,m⟩ <;> cases eq
  obtain ⟨_,_,_,_,mute⟩ := m.returns back
  exact ((m.moves.mute.trans mute) live).2.trans o

theorem copy_goes_on {c : Evm fork Meter} {msg : Message fork} {k : Resume fork Meter} {n : Nat}
    (dec : decode (Tarn.drop e.pc (bytes e.code)) = some (.extcodecopy,n)) :
    EthLib.Execution.Evm.step fork e ≠ .ok (.child c msg k) := by
  intro hs
  obtain ⟨op,tr,eq⟩ := decode_eq e dec
  cases op <;> cases tr
  have eq : EthLib.Execution.Evm.step fork e = (.next <$> extcodecopyStep e) := eq
  rw [eq] at hs
  cases hr : extcodecopyStep e <;> rw [hr] at hs <;> cases hs

/-- A stock instruction in the machine, where it asks nothing. -/
theorem base {i : Instr} {n : Nat} (dec : decode (Tarn.drop e.pc (bytes e.code)) = some (i,n))
    (shut : ¬ EVM.Opens cd.chain i (view e).stack) :
    EVM.Agrees s (fun ret => i ≠ .staticcall → ret = bytes e.returnData)
      (execI cd.toCall (bytes e.code) i (e.pc+n) (view e)) (EVM.step cd (bytes e.code) (state e s)) := by
  rw [EVM.step,show EVM.fetch (bytes e.code) (state e s).pc = _ from EVM.fetch_stock dec]
  exact EVM.base_step cd (bytes e.code) (state e s) (e.pc+n) i shut

/-! ### Steps that give a caller no answer -/

/-- The callee is stuck, asks or halts. -/
def Blocked : Action → Prop
  | .stuck | .exit (.ask ..) | .exit (.done .halts) => True
  | _ => False

theorem Blocked.unanswered {code : List Nat} {m : EVM.State} (h : Blocked (EVM.step cd code m)) :
    ∀ fuel, closed cd code fuel m = none
  | 0 => rfl
  | n+1 => by
    rw [closed]
    split
    · rfl
    revert h
    cases EVM.step cd code m with
    | next | invoke => exact False.elim
    | stuck => exact fun _ => rfl
    | exit b =>
      cases b with
      | ask => exact fun _ => rfl
      | done r => cases r <;> first | exact fun _ => rfl | exact False.elim

/-- The instructions that a static frame may not run. -/
def Protected : EVM.Instr → Prop
  | .sstore | .tstore | .log _ | .selfdestruct => True
  | _ => False

theorem static_halt {code : List Nat} {m : EVM.State} {pc : Nat} {op : EVM.Instr}
    (static : cd.static = true) (write : Protected op) (args : EVM.execute cd code m pc op ≠ .stuck) :
    EVM.execute cd code m pc op = .exit (.done .halts) := by
  obtain ⟨p,st,mem,own,ret⟩ := m
  cases op <;> try cases write
  all_goals
    rcases st with _ | ⟨x,_ | ⟨y,st⟩⟩ <;>
      simp only [EVM.execute,static,ite_true] at args ⊢
  all_goals first | contradiction | (split at args <;> first | contradiction | (rename_i le; rw [ite_eq_left le]))

theorem write_blocked {code : List Nat} {m : EVM.State} {pc : Nat} {op : EVM.Instr}
    (static : cd.static = true) (write : Protected op) : Blocked (EVM.execute cd code m pc op) := by
  by_cases args : EVM.execute cd code m pc op = .stuck
  · rw [args]; trivial
  · rw [static_halt static write args]; trivial

theorem far_blocked {code : List Nat} {m : EVM.State} {pc : Nat} {op : EVM.Instr}
    (static : cd.static = true) (away : op ∈ far) (goes : op ≠ .stop) :
    Blocked (EVM.execute cd code m pc op) := by
  obtain ⟨p,st,mem,own,ret⟩ := m
  simp only [far,List.mem_cons,List.not_mem_nil,or_false] at away
  rcases away with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  case inr.inr.inr.inr.inr.inr.inr.inr.inr.inr => exact absurd rfl goes
  all_goals
    rcases st with _|⟨a,_|⟨b,_|⟨c,_|⟨d,_|⟨f,_|⟨g,_|⟨h,st⟩⟩⟩⟩⟩⟩⟩ <;> try trivial
  all_goals
    simp only [EVM.execute,static,true_or,true_and,ite_true]
    try trivial
  -- `split` would enter the function that takes the reply.
  all_goals
    by_cases high : 2^160 ≤ b
    · simp only [high,ite_true] <;> trivial
    simp only [high,ite_false]
    try trivial
  by_cases paid : 0 < c <;> simp only [paid,ite_true,ite_false] <;> trivial

/-- A STATICCALL with any gas operand but `W - 1` asks. -/
theorem open_blocked (at_ : AtCall e) (opened : ¬ Sealed e) :
    Blocked (EVM.step cd (bytes e.code) (state e s)) := by
  have gas : ∀ g, (e.stack.val.map BitVec.toNat).head? = some g → g ≠ W - 1 :=
    fun g h eq => opened ⟨at_,by rw [← List.head?_map,h,eq]⟩
  rw [steps (EVM.fetch_stock at_)]
  simp only [state,EVM.frame,view,EVM.ofStock]
  generalize e.stack.val.map BitVec.toNat = st at gas
  rcases st with _|⟨a,_|⟨b,_|⟨c,_|⟨d,_|⟨f,_|⟨g,st⟩⟩⟩⟩⟩⟩ <;> try trivial
  simp only [EVM.execute,ite_eq_left (gas a rfl)]
  by_cases high : 2^160 ≤ b
  · simp only [high,ite_true] <;> trivial
  · simp only [high,ite_false] <;> trivial

/-- A stock instruction that asks: a copy of code the chain does not know. -/
theorem opens_blocked {i : Instr} {n : Nat} (dec : decode (Tarn.drop e.pc (bytes e.code)) = some (i,n))
    (opens : EVM.Opens cd.chain i (view e).stack) : Blocked (EVM.step cd (bytes e.code) (state e s)) := by
  rw [EVM.step,show EVM.fetch (bytes e.code) (state e s).pc = _ from EVM.fetch_stock dec]
  obtain ⟨q,k,eq⟩ := EVM.base_asks cd (bytes e.code) (state e s) (e.pc+n) i opens
  change Blocked (EVM.execute cd (bytes e.code) (state e s) (e.pc+n) (EVM.ofStock i))
  rw [eq]; trivial

/-! ### The callee's frame -/

theorem Held.effects (h : Held e f) : effects f = effects e := by
  have st := h.state
  simp only [world,Prod.mk.injEq] at st
  simp only [Osaka.effects,st,h.logs]

/-- The callee of a STATICCALL starts as the model starts it. -/
theorem callee_rel {c : Evm fork Meter} {msg : Message fork} {k : Resume fork Meter} {a : Args}
    (h : Rel cd (state e s) e)
    (hc : callStep .staticcall e = .ok (.child c msg k)) (p : Prepared e c msg k a) :
    Rel (EVM.callee cd a.addr.toNat (mem e.memory) a.src.toNat a.len.toNat)
      (state (initial c msg) (seen msg.currentTarget c.state)) (initial c msg) := by
  obtain ⟨o,l⟩ : ∃ o, Launch .staticcall e c msg k o := by
    rcases call_cases hc with ⟨_,eq,_⟩ | ⟨_,_,eq,_⟩ | ⟨_,_,_,o,eq,l⟩ <;> cases eq
    exact ⟨o,l⟩
  have same : o.addr = a.addr := by
    have eq := l.stack.symm.trans p.stack
    simp only [Operands.stack,Args.stack] at eq
    exact (List.cons.inj (List.cons.inj eq).2).1
  have begun : StateRel fresh (initial c msg) := start_rel ..
  refine ⟨(show StateRel (view _) _ from begun.machine ▸ begun),
    ⟨input_matches (cd := cd.toCall) h.base h.env.toInputs p,?_,?_,?_,?_⟩,?_,rfl⟩
  · show a.addr.toNat % 2^160 = msg.currentTarget.toU256.toNat
    rw [l.current,same]; exact (masked_word _).symm
  · show cd.self % 2^160 % 2^160 = msg.caller.toU256.toNat
    rw [Nat.mod_mod,l.sender,h.env.self]; rfl
  · exact p.static.symm
  · show cd.blockCtx = context msg
    rw [h.env.block]
    unfold context
    rw [l.around.1,l.around.2]
  · exact World.of_seen (l := []) (by unfold own; rfl)

/-- What is known of the callee's run is known of the callee. -/
theorem callee_answers {c child : Evm fork Meter} {msg : Message fork} {k : Resume fork Meter} {a : Args} {fuel : Nat}
    (h : Rel cd (state e s) e) (hc : callStep .staticcall e = .ok (.child c msg k))
    (p : Prepared e c msg k a) (body : ChildRun c msg child) (target : Target cd.chain a c msg)
    (run : precompileAddress fork msg = none → ∀ sub, RunsFrame (initial c msg) sub →
      child.error = sub.error → child.output = sub.output → ∀ own ans,
      Rel (EVM.callee cd a.addr.toNat (mem e.memory) a.src.toNat a.len.toNat) (state (initial c msg) own) (initial c msg) →
      closed (EVM.callee cd a.addr.toNat (mem e.memory) a.src.toNat a.len.toNat) (bytes (initial c msg).code) fuel
        (state (initial c msg) own) = some ans →
      ans = told (some sub) ∧ effects sub = effects (initial c msg)) :
    Precompile.ofAddr a.addr.toNat = none → ∀ ans,
      closed (EVM.callee cd a.addr.toNat (mem e.memory) a.src.toNat a.len.toNat)
        (cd.chain.codeAt a.addr.toNat) fuel (EVM.start blank) = some ans →
      ans = told (some child) ∧ effects child = effects (initial c msg) := by
  intro hp ans model
  simp only [Target,hp] at target
  obtain ⟨sub,loop,err,output,kept⟩ := child_loop_effects body (by rw [p.target]; rfl) p.zero target.1
  have begun : StateRel fresh (initial c msg) := start_rel ..
  have here (own : Own) : EVM.start own = state (initial c msg) own := by
    unfold state; rw [← begun.machine]; rfl
  rw [target.2,EVM.closed_own _ _ _ _ (seen msg.currentTarget c.state),here] at model
  obtain ⟨eq,keep⟩ := run target.1 sub loop err output _ ans (callee_rel h hc p) model
  exact ⟨by rw [eq]; simp only [told,err,output],kept keep⟩

theorem answer_said {out : Outcome} (own : Own) : EVM.answer (EVM.ended own out) = some (EVM.said out) := by
  cases out <;> simp only [EVM.ended,EVM.answer,EVM.said,Kernel.flatMap_wordBytes]

theorem said_told {out : Outcome} (h : SameOutcome out z) : EVM.said out = told (some z) := by
  simp only [told,h.error,h.output]
  cases out <;> rfl

/-- The answer that the model computes for a callee is EthLib's. -/
theorem closed_agrees (matchingEnv : Matching ch root result mode)
    (paid : mode = true → Paid root result) (guarded : mode = false → Discipline root result)
    (fuel : Nat) {cd : TxCall} {s : Own} {e z : Evm fork Meter} {ans : Bool × List Nat}
    (chain : cd.chain = ch) (static : cd.static = true) (h : Rel cd (state e s) e)
    (silent : e.output = .empty) (vis : Visit root result e z) (loop : RunsFrame e z)
    (goal : mode = true ∨ z.error = none)
    (model : closed cd (bytes e.code) fuel (state e s) = some ans) :
    ans = told (some z) ∧ effects z = effects e := by
  induction fuel generalizing cd s e z ans with
  | zero => cases model
  | succ fuel ih =>
    have live := h.base.running
    have rel : StateRel (view e) e := h.base
    have env := h.env.toInputs
    obtain ⟨acc,targets⟩ := matchingEnv vis live goal
    have loud : ¬ Blocked (EVM.step cd (bytes e.code) (state e s)) := fun b => by
      rw [b.unanswered] at model; cases model
    have shut (at_ : AtCall e) : Sealed e := Classical.byContradiction fun o => loud (open_blocked at_ o)
    have quiet : e.message.isStatic = true := h.env.static.symm.trans static
    rw [closed] at model
    split at model
    · cases model
    cases unroll loop live with
    | error hs eq =>
      rcases goal with exactMode | success
      · exact False.elim ((paid exactMode vis live).1 _ hs)
      · subst z; cases success
    | resumeError hs body back eq =>
      rcases goal with exactMode | success
      · exact False.elim ((paid exactMode vis live).2.1 hs body back)
      · subst z; cases success
    | @next f hs tail =>
      have keep : effects f = effects e := by
        rcases step_cases hs with ⟨_,_,eq,_,held⟩ | ⟨_,_,_,eq,_⟩ <;> cases eq
        exact (held quiet).effects
      have go {s' : Own} (next : Rel cd (state f s') f) (code : f.code = e.code)
          (run : closed cd (bytes e.code) fuel (state f s') = some ans) :
          ans = told (some z) ∧ effects z = effects e := by
        rw [← code] at run
        obtain ⟨a,b⟩ := ih chain static next (next_silent hs next.base.running silent) (.next vis live hs tail)
          tail goal run
        exact ⟨a,b.trans keep⟩
      cases dec : decode (Tarn.drop e.pc (bytes e.code)) with
      | none =>
        cases ext : EVM.fetch (bytes e.code) e.pc with
        | none =>
          refine absurd ?_ loud
          rw [EVM.step,show EVM.fetch (bytes e.code) (state e s).pc = _ from ext]; trivial
        | some pair =>
          obtain ⟨op,n⟩ := pair
          obtain ⟨at_,away | ⟨tag,ht⟩⟩ := op_cases dec ext
          · by_cases stop : op = .stop
            · subst stop
              obtain ⟨eq,out,_⟩ := stop_ends h silent at_ hs
              rw [eq] at model
              rw [stopped tail out.halted]
              exact ⟨Option.some.inj (model.symm.trans (congrArg some (said_told out))),keep⟩
            · exact absurd (by rw [steps at_]; exact far_blocked static away stop) loud
          by_cases write : Protected op
          · exact absurd (by rw [steps at_]; exact write_blocked static write) loud
          obtain ⟨_,eq,s',action,next,code,_⟩ := extension_next h at_ ht
            (fun eq => absurd (by rw [eq]; trivial) write) hs
          cases eq
          rw [action] at model
          exact go next code model
      | some pair =>
        obtain ⟨i,n⟩ := pair
        have shuts : ¬ EVM.Opens cd.chain i (view e).stack := fun o => loud (opens_blocked dec o)
        rcases next_effects rel env (fun eq => acc _ chain n (eq ▸ dec)) dec hs with
          ⟨rfl,rfl,hc⟩ | ⟨hi,effect,_⟩
        · cases mode with
          | true => exact False.elim ((paid rfl vis live).2.2 (shut dec) f hc)
          | false => exact False.elim (no_direct_success (guarded rfl) vis live (shut dec) hc tail
              (goal.resolve_left (by decide)))
        have on := base (cd := cd) (s := s) dec shuts
        generalize execI cd.toCall (bytes e.code) i (e.pc+n) (view e) = action at effect on
        cases effect with
        | done hout =>
          rename_i out
          rw [show EVM.step cd (bytes e.code) (state e s) = .exit (.done (EVM.ended s out)) from on] at model
          rw [stopped tail hout.halted]
          exact ⟨Option.some.inj (model.symm.trans ((answer_said s).trans (congrArg some (said_told hout)))),keep⟩
        | next nextRel code msg =>
          obtain ⟨ret,same,on⟩ := on
          cases same hi
          rw [on,nextRel.machine] at model
          have rel' : StateRel (view f) f := nextRel.machine ▸ nextRel
          have w := World.move (e := e) (f := f) h.world keep
          rw [← msg] at w
          have back : f.returnData = e.returnData := by
            rcases next_effects rel env (fun eq => acc _ chain n (eq ▸ dec)) dec hs with ⟨eq,_⟩ | ⟨_,_,k⟩
            · exact absurd eq hi
            · exact congrArg (·.2.1) k
          rw [← back] at model
          exact go (s' := s) ⟨rel',h.env.move msg,w,rfl⟩ code model
    | @child c msg k child f hs body back tail =>
      cases dec : decode (Tarn.drop e.pc (bytes e.code)) with
      | none =>
        cases ext : EVM.fetch (bytes e.code) e.pc with
        | none =>
          refine absurd ?_ loud
          rw [EVM.step,show EVM.fetch (bytes e.code) (state e s).pc = _ from ext]; trivial
        | some pair =>
          obtain ⟨op,n⟩ := pair
          obtain ⟨at_,away | ⟨tag,ht⟩⟩ := op_cases dec ext
          · by_cases stop : op = .stop
            · subst stop
              rw [stop_dispatch at_] at hs
              cases hs
            · exact absurd (by rw [steps at_]; exact far_blocked static away stop) loud
          obtain ⟨run,_,eq⟩ := extension_step at_ ht
          rw [eq] at hs
          cases hr : run e <;> rw [hr] at hs <;> cases hs
      | some pair =>
        obtain ⟨i,n⟩ := pair
        cases single_step rel env (fun eq => acc _ chain n (eq ▸ dec)) dec hs with
        | localStep eq _ => cases eq
        | call hi hn hc prep _ =>
          subst i n
          obtain ⟨a,p⟩ := prep rfl
          have subGoal : mode = true ∨ child.error = none := by
            cases mode with
            | true => exact .inl rfl
            | false => exact .inr (child_success (guarded rfl) vis live (shut dec) hc p body back tail
                (goal.resolve_left (by decide)))
          have target := targets (shut dec) hc p body subGoal
          rw [← chain] at target
          have cont := closed_child (cd := cd) (s := s) rel p body target (shut dec) (fuel := fuel)
            (callee_answers h hc p body target fun ordinary sub loop err out own ans next run =>
              ih (cd := EVM.callee cd _ _ _ _) (s := own) chain rfl next rfl (.enter vis live (shut dec) hs body ordinary loop err out) loop
                (by rwa [← err]) run)
          obtain ⟨nextRel,code,message⟩ := resume_sim rel p back
          have done (safe : effects child = effects (initial c msg))
              (run : closed cd (bytes e.code) fuel (EVM.frame (a.after e child) s (bytes child.output)) = some ans) :
              ans = told (some z) ∧ effects z = effects e := by
            obtain ⟨keep,ret⟩ := resume_effects hc p back safe
            have w := World.move (e := e) (f := f) h.world keep
            rw [← message] at w
            rw [nextRel.machine,← code,← ret] at run
            obtain ⟨x,y⟩ := ih (s := s) chain static
              ⟨(show StateRel (view f) f from nextRel.machine ▸ nextRel),h.env.move message,w,rfl⟩
              (back_silent hs back (nextRel.machine ▸ nextRel).running silent)
              (.resume vis live hs body back tail) tail goal run
            exact ⟨x,y.trans keep⟩
          dsimp only at cont
          rcases cont with stuck | ⟨eq,safe⟩ | ⟨input,code',k',eq,ends⟩
          · rw [stuck] at loud; exact absurd trivial loud
          · rw [eq] at model; exact done safe model
          rw [eq] at model
          dsimp only at model
          split at model
          · rename_i x hx
            obtain ⟨same,safe⟩ := ends x hx
            rw [same] at model
            exact done safe model
          · cases model

end Osaka.Tx
