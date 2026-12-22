/- Frame refinement and failure isolation. A tree of the Tx model is matched
   with one EthLib run, question by question, and every answer is EthLib's
   own. These theorems start after message setup and do not model
   transaction validation. -/
import Bridge.Destroy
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
    · unfold own; rw [hl]; exact h.logs

/-- Steps of one frame in which no open call is made. A closed STATICCALL
    appears as one step. An open call is a question, and `Agree` meets it
    as one. -/
inductive Quiet : Frame → Frame → Prop where
  | refl {e : Frame} : Quiet e e
  | next {e f z : Frame} (live : e.running = true)
      (hs : EthLib.Execution.Evm.step .fusaka e = .ok (.next f)) (tail : Quiet f z) : Quiet e z
  | child {e c child f z : Frame} {msg k} (live : e.running = true)
      (hs : EthLib.Execution.Evm.step .fusaka e = .ok (.child c msg k)) (ro : msg.isStatic = true)
      (closed : Sealed e) (body : ChildRun c msg child) (back : k child = .ok f)
      (tail : Quiet f z) : Quiet e z

theorem Quiet.trans {a b c : Frame} (h : Quiet a b) (g : Quiet b c) : Quiet a c := by
  induction h with
  | refl => exact g
  | next live hs _ ih => exact .next live hs (ih g)
  | child live hs ro closed body back _ ih => exact .child live hs ro closed body back (ih g)

/-- The run from `e` to its last frame `z` follows the tree. At a question
    it passes a frame whose account is `s`, takes EthLib's answer there and
    follows that branch of the tree from the next frame on. -/
def Agree (e z : Frame) : Run → Prop
  | .pure ws t => Quiet e z ∧ SameOutcome (.returns ws) z ∧ World e.message.currentTarget t z.state z.substate ∧
      z.message = e.message
  | .raw bs t => Quiet e z ∧ SameOutcome (.raw bs) z ∧ World e.message.currentTarget t z.state z.substate ∧
      z.message = e.message
  | .reverts bs => Quiet e z ∧ SameOutcome (.reverts bs) z
  | .halts => Quiet e z ∧ z.error ≠ none
  | .destroys to t => Quiet e z ∧ Destroyed e.message.currentTarget to t z ∧ z.message = e.message
  | .ask q s k => ∃ a f ans, Quiet e a ∧ World e.message.currentTarget s a.state a.substate ∧
      Answered s a f q ans ∧ f.message = e.message ∧ Agree f z (k ans)

theorem Agree.before {out : Run} (path : Quiet e f) (msg : f.message = e.message)
    (h : Agree f z out) : Agree e z out := by
  cases out <;> simp only [Agree,msg] at h ⊢ <;> try exact ⟨path.trans h.1,h.2⟩
  obtain ⟨a,g,ans,tail,rest⟩ := h
  exact ⟨a,g,ans,path.trans tail,rest⟩

-- keepReads can deliver an exceptional halt as a successful step.
def Funded (root result : Frame) :=
  Paid root result ∧ ∀ ⦃e f⦄, Visit root result e result → e.running = true →
    (decode (Tarn.drop e.pc (bytes e.code)) = none ∨ AtCall e) →
    EthLib.Execution.Evm.step .fusaka e = .ok (.next f) → f.error = none

theorem base {i : Instr} {n : Nat} (hi : i ≠ .staticcall) (known : i = .extcodecopy → ¬ Blank cd.chain e)
    (dec : decode (Tarn.drop e.pc (bytes e.code)) = some (i,n)) :
    Tarn.Tx.step cd (bytes e.code) (state e s) =
    liftStep s (bytes e.returnData) (execI cd.toCall (bytes e.code) i (e.pc+n) (view e)) := by
  simp only [Tarn.Tx.step,fetch,decodeAt,view,dec,Tarn.Tx.execute,baseStep,baseRet]
  split
  · contradiction
  · split
    · rename_i eq none
      exfalso
      refine known rfl ?_
      cases hs : e.stack.val with
      | nil => rw [hs] at eq; cases eq
      | cons x st =>
        rw [hs,List.map_cons] at eq
        have eq := (List.cons.inj eq).1
        exact ⟨x,by rw [hs]; rfl,by simpa [eq] using none⟩
    · rfl
  · split <;> first | contradiction | rfl

/-- What a run assumes of the chain function, for the frames of `root` itself.
    A copied account has the code that `ch` gives, or none there and then the
    copy is a question. A closed STATICCALL meets `Matching`. -/
def Matches (ch : Chain) (root result : Frame) (mode : Bool) : Prop :=
  ∀ ⦃e⦄, Visit root result e result → e.running = true → (mode = true ∨ result.error = none) →
    (∀ cd : Call, cd.chain = ch → ∀ n,
      decode (Tarn.drop e.pc (bytes e.code)) = some (.extcodecopy,n) → Blank ch e ∨ Accounts cd e) ∧
    (Sealed e → ∀ ⦃c msg k child a⦄, callStep .staticcall e = .ok (.child c msg k) →
      Prepared e c msg k a → ChildRun c msg child → (mode = true ∨ child.error = none) →
      Target ch a c msg ∧ ∀ f, precompileAddress .fusaka msg = none → RunsFrame (initial c msg) f →
        child.error = f.error → child.output = f.output → Matching ch (initial c msg) f mode)

theorem _root_.Osaka.Visit.trans {root result r r' e z : Frame} (h : Visit root result r r') (g : Visit r r' e z) :
    Visit root result e z := by
  induction g with
  | start => exact h
  | next _ live hs tail ih => exact .next ih live hs tail
  | resume _ live hs body back tail ih => exact .resume ih live hs body back tail
  | enter _ live closed hs body ordinary loop err out ih =>
    exact .enter ih live closed hs body ordinary loop err out

private theorem at_call {e c : Frame} {msg : Msg} {k : Resume} (at_ : AtCall e)
    (hc : callStep .staticcall e = .ok (.child c msg k)) :
    EthLib.Execution.Evm.step .fusaka e = .ok (.child c msg k) := by
  obtain ⟨op,tr,eq⟩ := decode_eq e at_
  cases op <;> cases tr
  exact eq.trans hc

theorem _root_.Osaka.Matching.matches {ch : Chain} (h : Matching ch root result mode) : Matches ch root result mode := by
  intro e vis live goal
  obtain ⟨acc,targets⟩ := h vis live goal
  refine ⟨fun cd chain n dec => .inr (acc cd chain n dec),fun closed c msg k child a hc p body good => ?_⟩
  refine ⟨targets closed hc p body good,fun f ordinary loop err out => ?_⟩
  exact fun _ _ v => h ((Visit.enter vis live closed (at_call closed.1 hc) body ordinary loop err out).trans v)

/-- What a segment from `e` leaves: the end of the run, or a question with
    its answer and the frame from which the model goes on. -/
def Stops (cd : TxCall) (root e z : Frame) : Boundary → Prop
  | .done out => Agree e z out
  | .ask q s k => ∃ a f ans s', Quiet e a ∧ World e.message.currentTarget s a.state a.substate ∧
      Answered s a f q ans ∧ k ans = state f s' ∧ Rel cd (state f s') f ∧ f.code = e.code ∧
      f.message = e.message ∧ Occupied f.message.currentTarget f.state ∧ f.output = .empty ∧
      Visit root z f z ∧ RunsFrame f z

theorem Stops.before {b : Boundary} (path : Quiet e f) (code : f.code = e.code)
    (msg : f.message = e.message) (h : Stops cd root f z b) : Stops cd root e z b := by
  cases b with
  | done => exact Agree.before path msg h
  | ask =>
    obtain ⟨a,g,ans,s',tail,w,answered,eq,rel,hc,hm,rest⟩ := h
    exact ⟨a,g,ans,s',path.trans tail,msg ▸ w,answered,eq,rel,hc.trans code,hm.trans msg,rest⟩

private theorem next_alive {b : Address} (hs : EthLib.Execution.Evm.step .fusaka e = .ok (.next f))
    (o : Occupied b e.state) : Occupied b f.state := by
  rcases step_cases hs with ⟨_,_,eq,m,_⟩ | ⟨_,_,_,eq,_⟩ <;> cases eq
  exact m.state.occupied o

private theorem back_alive {b : Address} {c child : Frame} {msg : Msg} {k : Resume}
    (hs : EthLib.Execution.Evm.step .fusaka e = .ok (.child c msg k)) (body : ChildRun c msg child)
    (back : k child = .ok f) (o : Occupied b e.state) : Occupied b f.state := by
  rcases step_cases hs with ⟨_,_,eq,_⟩ | ⟨_,_,_,eq,m⟩ <;> cases eq
  rw [(m.returns back).1]
  exact child_occupied body (m.spares o)

private theorem next_silent (hs : EthLib.Execution.Evm.step .fusaka e = .ok (.next f)) (live : f.running = true)
    (o : e.output = .empty) : f.output = .empty := by
  rcases step_cases hs with ⟨_,_,eq,m,_⟩ | ⟨_,_,_,eq,_⟩ <;> cases eq
  exact (m.mute live).2.trans o

private theorem back_silent {c child : Frame} {msg : Msg} {k : Resume}
    (hs : EthLib.Execution.Evm.step .fusaka e = .ok (.child c msg k)) (back : k child = .ok f)
    (live : f.running = true) (o : e.output = .empty) : f.output = .empty := by
  rcases step_cases hs with ⟨_,_,eq,_⟩ | ⟨_,_,_,eq,m⟩ <;> cases eq
  obtain ⟨_,_,_,_,mute⟩ := m.returns back
  exact ((m.moves.mute.trans mute) live).2.trans o

private theorem copy_goes_on {c : Frame} {msg : Msg} {k : Resume} {n : Nat}
    (dec : decode (Tarn.drop e.pc (bytes e.code)) = some (.extcodecopy,n)) :
    EthLib.Execution.Evm.step .fusaka e ≠ .ok (.child c msg k) := by
  intro hs
  obtain ⟨op,tr,eq⟩ := decode_eq e dec
  cases op <;> cases tr
  have eq : EthLib.Execution.Evm.step .fusaka e = (.next <$> extcodecopyStep e) := eq
  rw [eq] at hs
  cases hr : extcodecopyStep e <;> rw [hr] at hs <;> cases hs

private theorem at_make {o : Making} {two : Bool} (salted : o.salt.isSome = two)
    (ext : extension (Tarn.drop e.pc (bytes e.code)) = some (if two then .create2 else .create)) :
    AtMake (o.salt.map BitVec.toNat) e := by
  unfold AtMake
  rw [Option.isSome_map,salted]
  exact ext

theorem segment_agrees (matchingEnv : Matches cd.chain root result mode)
    (paid : mode = true → Funded root result)
    (guarded : mode = false → Discipline root result)
    (goal : mode = true ∨ result.error = none)
    (fuel : Nat) {b : Boundary} (h : Rel cd (state e s) e)
    (alive : Occupied e.message.currentTarget e.state) (silent : e.output = .empty)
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
    have meets {f : Frame} (vis : Visit root result f result) (tail : RunsFrame f result)
        (o : Occupied e.message.currentTarget f.state) (quiet : f.running = true → f.output = .empty)
        (h : Tarn.Tx.step cd (bytes e.code) (state e s) = .stuck ∨
          Meets cd s e f (Tarn.Tx.step cd (bytes e.code) (state e s))) : Stops cd root e result b := by
      rw [segment] at model
      rcases h with stuck | ⟨q,k,ans,s',ask,answered,eq,next,code,msg⟩
      · rw [stuck] at model; cases model
      rw [ask] at model
      cases model
      exact ⟨e,f,ans,s',.refl,World.still h.world (.of_world rfl) rfl,answered,eq,next,code,msg,by rw [msg]; exact o,
        quiet next.base.running,vis,tail⟩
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
        exact .before (.next live hs .refl) code msg (ih next (by rw [msg]; exact next_alive hs alive)
          (next_silent hs next.base.running silent) (.next vis live hs tail) tail run)
      have here : Visit root result f result := .next vis live hs tail
      have lives := next_alive hs alive
      have mute := fun r => next_silent hs r silent
      have sound (at_ : decode (Tarn.drop e.pc (bytes e.code)) = none ∨ AtCall e)
          (halt : f.running = false) (bad : f.error ≠ none) : False := by
        rcases goal with exactMode | success
        · exact bad ((paid exactMode).2 vis live at_ hs)
        · rw [stopped tail halt] at success
          exact bad success
      have refused {kind : CallKind} (at_ : decode (Tarn.drop e.pc (bytes e.code)) = none ∨ AtCall e)
          (hc : callStep kind e = .ok (.next f)) : ∃ o, Went kind e f o none ∧
            (kind = .call → e.message.isStatic = true → o.value = 0) := by
        rcases call_cases hc with ⟨_,eq,_,halt,bad⟩ | ⟨_,o,eq,why,dynamic⟩ | ⟨_,_,_,_,eq,_⟩ <;> cases eq
        · exact False.elim (sound at_ halt bad)
        · exact ⟨o,.refused hs why,dynamic⟩
      have unmade {two : Bool} (at_ : decode (Tarn.drop e.pc (bytes e.code)) = none)
          (hc : createStep two e = .ok (.next f)) : ∃ o, Made e f o none ∧ o.salt.isSome = two := by
        rcases make_cases hc with ⟨_,eq,halt,bad⟩ | ⟨_,o,eq,why,salted⟩ | ⟨_,_,_,_,eq,_⟩ <;> cases eq
        · exact False.elim (sound (.inl at_) halt bad)
        · exact ⟨o,.refused hs why,salted⟩
      cases dec : decode (Tarn.drop e.pc (bytes e.code)) with
      | none =>
        cases ext : extension (Tarn.drop e.pc (bytes e.code)) with
        | none => simp [segment,Tarn.Tx.step,view,fetch,decodeAt,dec,ext] at model
        | some op =>
          rcases op_cases op ⟨_,ext⟩ with away | ⟨tag,ht⟩
          case inl =>
            simp only [far,List.mem_cons,List.not_mem_nil,or_false] at away
            rcases away with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · obtain ⟨_,k,eq,ask,ans,next,code,msg⟩ := gas_next h dec ext hs
              cases eq
              exact meets here tail lives mute (.inr ⟨_,k,f.gas,s,ask,⟨live,ext,hs,rfl⟩,ans,next,code,msg⟩)
            · obtain ⟨o,went,dynamic⟩ := refused (.inl dec) (call_dispatch ext ▸ hs)
              exact meets here tail lives mute (went.meets h dec (show At .call e from ext) (by decide) dynamic)
            · obtain ⟨o,went,dynamic⟩ := refused (.inl dec) (callcode_dispatch ext ▸ hs)
              exact meets here tail lives mute (went.meets h dec (show At .callcode e from ext) (by decide) dynamic)
            · obtain ⟨o,went,dynamic⟩ := refused (.inl dec) (delegate_dispatch ext ▸ hs)
              exact meets here tail lives mute (went.meets h dec (show At .delegatecall e from ext) (by decide) dynamic)
            · exact meets here tail lives mute (.inr (balance_meets h dec ext hs))
            · exact meets here tail lives mute (.inr (size_meets h dec ext hs))
            · exact meets here tail lives mute (.inr (hash_meets h dec ext hs))
            · have good : f.error = none := Decidable.byContradiction fun bad => sound (.inl dec) (destroy_stops ext hs) bad
              obtain ⟨to,eq,ends,msg⟩ := destroy_ends h alive silent dec ext hs good
              rw [segment,eq] at model
              cases model
              rw [stopped tail (destroy_stops ext hs)]
              exact ⟨.next live hs .refl,ends,msg⟩
            · obtain ⟨o,made,salted⟩ := unmade dec (create_dispatch ext ▸ hs)
              exact meets here tail lives mute (.inr (made.meets h alive dec (at_make salted ext)))
            · obtain ⟨o,made,salted⟩ := unmade dec (create2_dispatch ext ▸ hs)
              exact meets here tail lives mute (.inr (made.meets h alive dec (at_make salted ext)))
            · obtain ⟨eq,out,w,msg⟩ := stop_ends h silent dec ext hs
              rw [segment,eq] at model
              cases model
              rw [stopped tail out.halted]
              exact ⟨.next live hs .refl,out,w,msg⟩
          rw [segment] at model
          have clean : op = .sstore → ∀ b, (.next f : Result) = .next b → ¬ Exceptional b := by
            rintro _ b eq bad
            cases eq
            obtain ⟨_,_,he⟩ := id bad
            exact sound (.inl dec) (by rw [he]; rfl) bad.failed
          obtain ⟨_,eq,s',action,next,code,msg⟩ := extension_next h dec ext ht clean hs
          cases eq
          rw [action] at model
          exact go next code msg model
      | some pair =>
        obtain ⟨i,n⟩ := pair
        by_cases blank : i = .extcodecopy ∧ Blank cd.chain e
        case pos =>
          obtain ⟨rfl,none⟩ := blank
          exact meets here tail lives mute (.inr (code_meets h dec none hs))
        have known := fun (eq : i = .extcodecopy) none => blank ⟨eq,none⟩
        rcases next_effects rel env (fun eq => (acc _ rfl n (eq ▸ dec)).resolve_left (known eq)) dec hs with
          ⟨rfl,rfl,hc⟩ | ⟨hi,effect,keep⟩
        · by_cases closed : Sealed e
          case neg =>
            obtain ⟨o,went,_⟩ := refused (.inr dec) hc
            exact meets here tail lives mute (went.meets_static h alive dec closed)
          cases mode with
          | true => exact False.elim (((paid rfl).1 vis live).2.2 closed f hc)
          | false => exact False.elim (no_direct_success (guarded rfl) vis live closed hc tail
              (goal.resolve_left (by decide)))
        rw [segment] at model
        rw [base (s := s) hi known dec] at model
        generalize hx : execI cd.toCall (bytes e.code) i (e.pc+n) (view e) = action at effect model
        cases effect with
        | done hout =>
          cases model
          rw [stopped tail hout.halted]
          have w := World.move (e := e) (f := f) h.world (congrArg Prod.fst keep)
          rename_i o
          have last : Quiet e f := .next live hs .refl
          cases o <;> first | exact ⟨last,hout,w,congrArg (·.2.2) keep⟩ | exact ⟨last,hout⟩
        | next nextRel code msg =>
          have w := World.move (e := e) (f := f) h.world (congrArg Prod.fst keep)
          rw [← msg] at w
          have ret : f.returnData = e.returnData := congrArg (·.2.1) keep
          have rel' : StateRel (view f) f := nextRel.machine ▸ nextRel
          apply go (s' := s) ⟨rel',h.env.move msg,w,rfl⟩ code msg
          simp only [liftStep,nextRel.machine,← ret] at model
          exact model
    | @child c msg k child f hs body back tail =>
      have here : Visit root result f result := .resume vis live hs body back tail
      have lives := back_alive hs body back alive
      have mute := fun r => back_silent hs back r silent
      have ran {kind : CallKind} (hc : callStep kind e = .ok (.child c msg k)) :
          ∃ o, Went kind e f o (some child) ∧
            (kind = .call → e.message.isStatic = true → o.value = 0) := by
        rcases call_cases hc with ⟨_,eq,_⟩ | ⟨_,_,eq,_⟩ | ⟨_,_,_,o,eq,l⟩ <;> cases eq
        exact ⟨o,.ran hs l body back,l.dynamic⟩
      have made {two : Bool} (hc : createStep two e = .ok (.child c msg k)) :
          ∃ o, Made e f o (some (msg.currentTarget,child)) ∧ o.salt.isSome = two := by
        rcases make_cases hc with ⟨_,eq,_⟩ | ⟨_,_,eq,_⟩ | ⟨_,_,_,o,eq,l,salted⟩ <;> cases eq
        exact ⟨o,.ran hs l body back,salted⟩
      cases dec : decode (Tarn.drop e.pc (bytes e.code)) with
      | none =>
        cases ext : extension (Tarn.drop e.pc (bytes e.code)) with
        | none => simp [segment,Tarn.Tx.step,view,fetch,decodeAt,dec,ext] at model
        | some op =>
          rcases op_cases op ⟨_,ext⟩ with away | ⟨tag,ht⟩
          case inl =>
            simp only [far,List.mem_cons,List.not_mem_nil,or_false] at away
            rcases away with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · rw [gas_dispatch ext] at hs
              cases hr : readGas e <;> rw [hr] at hs <;> cases hs
            · obtain ⟨o,went,dynamic⟩ := ran (call_dispatch ext ▸ hs)
              exact meets here tail lives mute (went.meets h dec (show At .call e from ext) (by decide) dynamic)
            · obtain ⟨o,went,dynamic⟩ := ran (callcode_dispatch ext ▸ hs)
              exact meets here tail lives mute (went.meets h dec (show At .callcode e from ext) (by decide) dynamic)
            · obtain ⟨o,went,dynamic⟩ := ran (delegate_dispatch ext ▸ hs)
              exact meets here tail lives mute (went.meets h dec (show At .delegatecall e from ext) (by decide) dynamic)
            · rw [balance_dispatch ext] at hs
              cases hr : balanceStep e <;> rw [hr] at hs <;> cases hs
            · rw [size_dispatch ext] at hs
              cases hr : extcodesizeStep e <;> rw [hr] at hs <;> cases hs
            · rw [hash_dispatch ext] at hs
              cases hr : extcodehashStep e <;> rw [hr] at hs <;> cases hs
            · rw [destroy_dispatch ext] at hs
              cases hr : selfdestructStep .fusaka e <;> rw [hr] at hs <;> cases hs
            · obtain ⟨o,made,salted⟩ := made (create_dispatch ext ▸ hs)
              exact meets here tail lives mute (.inr (made.meets h alive dec (at_make salted ext)))
            · obtain ⟨o,made,salted⟩ := made (create2_dispatch ext ▸ hs)
              exact meets here tail lives mute (.inr (made.meets h alive dec (at_make salted ext)))
            · rw [stop_dispatch ext] at hs
              cases hs
          obtain ⟨run,_,eq⟩ := extension_step ext ht
          rw [eq] at hs
          cases hr : run e <;> rw [hr] at hs <;> cases hs
      | some pair =>
        obtain ⟨i,n⟩ := pair
        cases single_step rel env (fun eq => absurd hs (copy_goes_on (eq ▸ dec))) dec hs with
        | localStep eq _ => cases eq
        | call hi hn hc prep _ =>
          subst i n
          by_cases closed : Sealed e
          case neg =>
            obtain ⟨o,went,_⟩ := ran hc
            exact meets here tail lives mute (went.meets_static h alive dec closed)
          obtain ⟨a,p⟩ := prep rfl
          have subGoal : mode = true ∨ child.error = none := by
            cases mode with
            | true => exact .inl rfl
            | false => exact .inr (child_success (guarded rfl) vis live closed hc p body back tail
                (goal.resolve_left (by decide)))
          obtain ⟨target,inside⟩ := targets closed hc p body subGoal
          have cont := closed_child (cd := cd) (s := s) rel p body target (fuel := fuel) (by
            intro hp y childModel
            simp only [Target, hp] at target
            obtain ⟨sub, subLoop, err, output, kept⟩ := child_loop_effects body (by rw [p.target]; rfl) p.zero target.1
            have subRel : StateRel fresh (initial c msg) := start_rel ..
            change exec _ _ _ fresh = some y at childModel
            rw [target.2, subRel.machine] at childModel
            have deep := Visit.enter vis live closed hs body target.1 subLoop err output
            have same := simulate_effects (inside sub target.1 subLoop err output)
              (fun hm _ _ v => (paid hm).1 (deep.trans v)) (fun hm _ _ _ v => guarded hm (deep.trans v)) fuel
              (cd := a.input e cd.chain) rfl (input_matches rel env p) (subRel.machine ▸ subRel) .start
              subLoop (by rwa [← err]) childModel
            exact ⟨err.trans same.1.error, (congrArg bytes output).trans same.1.output,
              kept same.2⟩) closed model
          obtain ⟨nextRel,code,message⟩ := resume_sim rel p back
          obtain ⟨cont,safe⟩ := cont
          obtain ⟨keep,ret⟩ := resume_effects hc p back safe
          have w := World.move (e := e) (f := f) h.world keep
          rw [← message] at w
          rw [nextRel.machine,← code,← ret] at cont
          refine .before (.child live hs p.static closed body back .refl) code message ?_
          exact ih (s := s) ⟨(show StateRel (view f) f from nextRel.machine ▸ nextRel),h.env.move message,w,rfl⟩ (by rw [message]; exact lives)
            (mute (nextRel.machine ▸ nextRel).running) (.resume vis live hs body back tail) tail cont

end Osaka.Tx

namespace Osaka.Tx
open EthLib.Base EthLib.Execution.Evm EthLib.Execution.State Tarn.Tx
open Tarn hiding Address U256 Bytes32

variable {cd : TxCall} {s : Own} {msg : Msg} {t : TransactionState} {u : Substate}
  {g : Nat} {z : Frame} {code : List Nat} {out : Run}

variable {root result e : Frame}

theorem from_agrees {mode : Bool} (matchingEnv : Matches cd.chain root result mode)
    (paid : mode = true → Funded root result)
    (guarded : mode = false → Discipline root result)
    (goal : mode = true ∨ result.error = none)
    (h : Rel cd (state e s) e) (alive : Occupied e.message.currentTarget e.state)
    (silent : e.output = .empty) (vis : Visit root result e result) (loop : RunsFrame e result)
    (model : From cd (bytes e.code) (state e s) out) : Agree e result out := by
  induction out generalizing e s with
  | ask q own next ih =>
    rw [From] at model
    obtain ⟨fuel,k,run,rest⟩ := model
    obtain ⟨a,f,ans,s',path,w,answered,eq,rel,code,msg,alive,silent,vis,tail⟩ :=
      segment_agrees matchingEnv paid guarded goal fuel h alive silent vis loop run
    exact ⟨a,f,ans,path,w,answered,msg,ih ans rel alive silent vis tail (code ▸ eq ▸ rest ans)⟩
  | _ =>
    rw [From] at model
    obtain ⟨fuel,run⟩ := model
    exact segment_agrees matchingEnv paid guarded goal fuel h alive silent vis loop run

structure Execution (cd : TxCall) (s : Own) (code : List Nat) (msg : Msg)
    (t : TransactionState) (u : Substate) (g : Nat) (z : Frame) (mode : Bool) : Prop where
  bytesEq : code = bytes msg.code
  env : Env cd (start msg t u g)
  world : World msg.currentTarget s t u
  eth : Executes msg t u g z
  matchingEnv : Matches cd.chain (start msg t u g) z mode
  /-- A deployed contract has code. One being created has a nonce. -/
  alive : Occupied msg.currentTarget t

theorem lift_segment {mode : Bool} (ex : Execution cd s code msg t u g z mode)
    (model : Tarn.Tx.Runs cd s code out)
    (paid : mode = true → Funded (start msg t u g) z)
    (guarded : mode = false → Discipline (start msg t u g) z)
    (goal : mode = true ∨ z.error = none) :
    Agree (start msg t u g) z out := by
  have init : StateRel fresh (start msg t u g) := start_rel ..
  have rel : Rel cd (state (start msg t u g) s) (start msg t u g) :=
    ⟨(show StateRel (view _) _ from init.machine ▸ init),ex.env,ex.world,rfl⟩
  change From cd code ⟨fresh,s,[]⟩ out at model
  rw [ex.bytesEq,init.machine] at model
  exact from_agrees ex.matchingEnv paid guarded goal rel ex.alive rfl .start
    ⟨g,Nat.le_refl g,ex.eth⟩ model

theorem runs_refines_ethlib_fusaka (ex : Execution cd s code msg t u g z true)
    (model : Tarn.Tx.Runs cd s code out)
    (paid : Funded (start msg t u g) z) : Agree (start msg t u g) z out :=
  lift_segment ex model (fun _ => paid) (by intro h; cases h) (.inl rfl)

theorem no_oog_forgery_under_arbitrary_gas (ex : Execution cd s code msg t u g z false)
    (model : Tarn.Tx.Runs cd s code out)
    (guarded : Discipline (start msg t u g) z) (success : z.error = none) :
    Agree (start msg t u g) z out :=
  lift_segment ex model (by intro h; cases h) (fun _ => guarded) (.inr success)

theorem halt_rejected (ex : Execution cd s code msg t u g z false)
    (model : Tarn.Tx.Runs cd s code .halts) (guarded : Discipline (start msg t u g) z) :
    z.error ≠ none := fun ok =>
  (no_oog_forgery_under_arbitrary_gas ex model guarded ok).2 ok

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
    (live : e.running = true) (dec : Sealed e) (after : AfterCall e f)
    (tail : RunsFrame f z) (zero : f.stack.val.head? = some 0)
    (parent : Frame) (before : TransactionState) :
    NoCommit before parent z :=
  rollback parent before (guarded vis live dec after tail zero)

end Osaka.Tx

namespace Osaka.Tx
open EthLib.Execution.Evm EthLib.Execution.State Tarn.Tx

theorem child_oog_no_commit {root result e z c child f : Frame} {msg : Msg}
    {a : Args} {k : Resume} (guarded : Discipline root result)
    (vis : Visit root result e z) (live : e.running = true) (dec : Sealed e)
    (hc : callStep .staticcall e = .ok (.child c msg k)) (p : Prepared e c msg k a)
    (body : ChildRun c msg child) (oog : child.error = some .outOfGas)
    (back : k child = .ok f) (tail : RunsFrame f z)
    (parent : Frame) (before : TransactionState) :
    NoCommit before parent z :=
  zero_status_no_commit guarded vis live dec (.resumed hc body back) tail
    (failed_resume p back (by rw [oog]; simp)) parent before

def Protected : Tarn.Tx.Op → Prop
  | .sstore | .tstore | .log _ | .selfdestruct => True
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
    obtain ⟨_,ha,_⟩ := sim h hr (fun _ => bad)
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
