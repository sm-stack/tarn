/- Frame refinement and failure isolation. A tree of the Tx model is matched
   with one EthLib run, question by question, and every answer is EthLib's
   own. These theorems start after message setup and do not model
   transaction validation. -/
import Bridge.Satellite
import Bridge

namespace Osaka.Tx
open EthLib.Base EthLib.Execution.Evm Tarn.Tx
open Tarn hiding Address U256 Bytes32
open EVM (segment From Boundary)

variable {fork : Fork} {Meter : Type} [GasMeter Meter] [LawfulGasMeter Meter] [Exact Meter]
  [Late fork] [Metered fork Meter]

variable {cd : TxCall} {s : Own} {e f z root result : Evm fork Meter} {mode : Bool}

/-- Steps of one frame in which no open call is made. A closed STATICCALL
    appears as one step. An open call is a question, and `Agree` meets it
    as one. -/
inductive Quiet : Evm fork Meter → Evm fork Meter → Prop where
  | refl {e : Evm fork Meter} : Quiet e e
  | next {e f z : Evm fork Meter} (live : e.running = true)
      (hs : EthLib.Execution.Evm.step fork e = .ok (.next f)) (tail : Quiet f z) : Quiet e z
  | child {e c child f z : Evm fork Meter} {msg k} (live : e.running = true)
      (hs : EthLib.Execution.Evm.step fork e = .ok (.child c msg k)) (ro : msg.isStatic = true)
      (closed : Sealed e) (body : ChildRun c msg child) (back : k child = .ok f)
      (tail : Quiet f z) : Quiet e z

theorem Quiet.trans {a b c : Evm fork Meter} (h : Quiet a b) (g : Quiet b c) : Quiet a c := by
  induction h with
  | refl => exact g
  | next live hs _ ih => exact .next live hs (ih g)
  | child live hs ro closed body back _ ih => exact .child live hs ro closed body back (ih g)

/-- The run from `e` to its last frame `z` follows the tree. At a question
    it passes a frame whose account is `s`, takes EthLib's answer there and
    follows that branch of the tree from the next frame on. -/
def Agree (e z : Evm fork Meter) : Run → Prop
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
def Funded (root result : Evm fork Meter) :=
  Paid root result ∧ ∀ ⦃e f⦄, Visit root result e result → e.running = true →
    (decode (Tarn.drop e.pc (bytes e.code)) = none ∨ AtCall e) →
    EthLib.Execution.Evm.step fork e = .ok (.next f) → f.error = none

/-- What a run assumes of the chain function, for the frames of `root` itself.
    A copied account has the code that `ch` gives, or none there and then the
    copy is a question. A closed STATICCALL meets `Matching`. -/
def Matches (ch : Chain) (root result : Evm fork Meter) (mode : Bool) : Prop :=
  ∀ ⦃e⦄, Visit root result e result → e.running = true → (mode = true ∨ result.error = none) →
    (∀ cd : Call, cd.chain = ch → ∀ n,
      decode (Tarn.drop e.pc (bytes e.code)) = some (.extcodecopy,n) → Blank ch e ∨ Accounts cd e) ∧
    (Sealed e → ∀ ⦃c msg k child a⦄, callStep .staticcall e = .ok (.child c msg k) →
      Prepared e c msg k a → ChildRun c msg child → (mode = true ∨ child.error = none) →
      Target ch a c msg ∧ ∀ f, precompileAddress fork msg = none → RunsFrame (initial c msg) f →
        child.error = f.error → child.output = f.output → Matching ch (initial c msg) f mode)

/-- Each creation that a frame of the run makes has an initcode of at most
    49152 bytes, the limit of the model. Up to BPO5 that is also the limit of
    the chain, and this asks nothing. From Glamsterdam on the chain takes
    131072 bytes: it goes on where the model halts. -/
def SmallInit (root result : Evm fork Meter) : Prop := .glamsterdam ≤ fork →
  ∀ ⦃e⦄, Visit root result e result → e.running = true → Fetches e .create ∨ Fetches e .create2 →
    ∀ len, e.stack.val[2]? = some len → len.toNat ≤ 49152

theorem SmallInit.osaka {root result : Frame} : SmallInit root result :=
  fun late => absurd late (by decide)

private theorem sized {root result e f : Evm fork Meter} {o : Making} {two : Bool}
    {w : Option (EthLib.Base.Address × Evm fork Meter)} (small : SmallInit root result)
    (live : e.running = true) (vis : Visit root result e result)
    (ext : Fetches e (if two then .create2 else .create)) (g : Made e f o w)
    (late : .glamsterdam ≤ fork) : o.size.toNat ≤ 49152 := by
  refine small late vis live ?_ o.size (by rw [g.stack]; rfl)
  cases two <;> first | exact .inl ext | exact .inr ext

theorem _root_.Osaka.Visit.trans {root result r r' e z : Evm fork Meter} (h : Visit root result r r')
    (g : Visit r r' e z) :
    Visit root result e z := by
  induction g with
  | start => exact h
  | next _ live hs tail ih => exact .next ih live hs tail
  | resume _ live hs body back tail ih => exact .resume ih live hs body back tail
  | enter _ live closed hs body ordinary loop err out ih =>
    exact .enter ih live closed hs body ordinary loop err out

private theorem at_call {e c : Evm fork Meter} {msg : Message fork} {k : Resume fork Meter} (at_ : AtCall e)
    (hc : callStep .staticcall e = .ok (.child c msg k)) :
    EthLib.Execution.Evm.step fork e = .ok (.child c msg k) := by
  obtain ⟨op,tr,eq⟩ := decode_eq e at_
  cases op <;> cases tr
  simp only [dispatch,instruction,messageInstruction,returnOpStep,callInstruction,callInstructionFor,
    Late.byzantium,ite_true] at eq
  exact eq.trans hc

theorem _root_.Osaka.Matching.matches {ch : Chain} (h : Matching ch root result mode) : Matches ch root result mode := by
  intro e vis live goal
  obtain ⟨acc,targets⟩ := h vis live goal
  refine ⟨fun cd chain n dec => .inr (acc cd chain n dec),fun closed c msg k child a hc p body good => ?_⟩
  refine ⟨targets closed hc p body good,fun f ordinary loop err out => ?_⟩
  exact fun _ _ v => h ((Visit.enter vis live closed (at_call closed.1 hc) body ordinary loop err out).trans v)

/-- What a segment from `e` leaves: the end of the run, or a question with
    its answer and the frame from which the model goes on. -/
def Stops (cd : TxCall) (root e z : Evm fork Meter) : Boundary → Prop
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

private theorem next_alive {b : Address} (hs : EthLib.Execution.Evm.step fork e = .ok (.next f))
    (o : Occupied b e.state) : Occupied b f.state := by
  rcases step_cases hs with ⟨_,_,eq,m,_⟩ | ⟨_,_,_,eq,_⟩ <;> cases eq
  exact m.state.occupied o

private theorem back_alive {b : Address} {c child : Evm fork Meter} {msg : Message fork} {k : Resume fork Meter}
    (hs : EthLib.Execution.Evm.step fork e = .ok (.child c msg k)) (body : ChildRun c msg child)
    (back : k child = .ok f) (o : Occupied b e.state) : Occupied b f.state := by
  rcases step_cases hs with ⟨_,_,eq,_⟩ | ⟨_,_,_,eq,m⟩ <;> cases eq
  rw [(m.returns back).1]
  exact child_occupied body (m.spares o)

private theorem at_make {o : Making} {two : Bool} (salted : o.salt.isSome = two)
    (ext : Fetches e (if two then .create2 else .create)) :
    AtMake (o.salt.map BitVec.toNat) e := by
  unfold AtMake
  rw [Option.isSome_map,salted]
  exact ext

theorem segment_agrees (matchingEnv : Matches cd.chain root result mode)
    (paid : mode = true → Funded root result)
    (guarded : mode = false → Discipline root result)
    (goal : mode = true ∨ result.error = none) (small : SmallInit root result)
    (fuel : Nat) {b : Boundary} (apart : Apart fork e.message.currentTarget) (h : Rel cd (state e s) e)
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
    have meets {f : Evm fork Meter} (vis : Visit root result f result) (tail : RunsFrame f result)
        (o : Occupied e.message.currentTarget f.state) (quiet : f.running = true → f.output = .empty)
        (h : EVM.step cd (bytes e.code) (state e s) = .stuck ∨
          Meets cd s e f (EVM.step cd (bytes e.code) (state e s))) : Stops cd root e result b := by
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
        exact .before (.next live hs .refl) code msg (ih (by rw [msg]; exact apart) next
          (by rw [msg]; exact next_alive hs alive)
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
        cases ext : EVM.fetch (bytes e.code) e.pc with
        | none =>
          rw [segment,EVM.step,show EVM.fetch (bytes e.code) (state e s).pc = _ from ext] at model
          cases model
        | some pair =>
          obtain ⟨op,n⟩ := pair
          obtain ⟨ext,away | ⟨tag,ht⟩⟩ := op_cases dec ext
          case inl =>
            simp only [far,List.mem_cons,List.not_mem_nil,or_false] at away
            rcases away with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · obtain ⟨_,k,eq,ask,ans,next,code,msg⟩ := gas_next h ext hs
              cases eq
              exact meets here tail lives mute (.inr ⟨_,k,GasMeter.gasLeft f.gas,s,ask,
                ⟨live,ext,hs,rfl⟩,ans,next,code,msg⟩)
            · obtain ⟨o,went,dynamic⟩ := refused (.inl dec) (call_dispatch ext ▸ hs)
              exact meets here tail lives mute (went.meets h (show At .call e from ext) (by decide) dynamic)
            · obtain ⟨o,went,dynamic⟩ := refused (.inl dec) (callcode_dispatch ext ▸ hs)
              exact meets here tail lives mute (went.meets h (show At .callcode e from ext) (by decide) dynamic)
            · obtain ⟨o,went,dynamic⟩ := refused (.inl dec) (delegate_dispatch ext ▸ hs)
              exact meets here tail lives mute (went.meets h (show At .delegatecall e from ext) (by decide) dynamic)
            · exact meets here tail lives mute (.inr (balance_meets h ext hs))
            · exact meets here tail lives mute (.inr (size_meets h ext hs))
            · exact meets here tail lives mute (.inr (hash_meets h ext hs))
            · have good : f.error = none := Decidable.byContradiction fun bad => sound (.inl dec) (destroy_stops ext hs) bad
              obtain ⟨to,eq,ends,msg⟩ := destroy_ends h alive silent ext hs good
              rw [segment,eq] at model
              cases model
              rw [stopped tail (destroy_stops ext hs)]
              exact ⟨.next live hs .refl,ends,msg⟩
            · obtain ⟨o,made,salted⟩ := unmade dec (create_dispatch ext ▸ hs)
              exact meets here tail lives mute (.inr (made.meets h alive (at_make salted ext)
                (sized (two := false) small rel.running vis ext made)))
            · obtain ⟨o,made,salted⟩ := unmade dec (create2_dispatch ext ▸ hs)
              exact meets here tail lives mute (.inr (made.meets h alive (at_make salted ext)
                (sized (two := true) small rel.running vis ext made)))
            · obtain ⟨eq,out,w,msg⟩ := stop_ends h silent ext hs
              rw [segment,eq] at model
              cases model
              rw [stopped tail out.halted]
              exact ⟨.next live hs .refl,out,w,msg⟩
          rw [segment] at model
          have clean : op = .sstore → ∀ b, (.next f : StepResult fork Meter) = .next b → ¬ Exceptional b := by
            rintro _ b eq bad
            cases eq
            obtain ⟨_,_,he⟩ := id bad
            exact sound (.inl dec) (by rw [he]; rfl) bad.failed
          obtain ⟨_,eq,s',action,next,code,msg⟩ := extension_next h ext ht clean hs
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
        have shut : ¬ EVM.Opens cd.chain i (view e).stack := by
          intro opens
          unfold EVM.Opens at opens
          split at opens
          · exact hi rfl
          · rename_i eq
            refine known rfl ?_
            cases hs : e.stack.val with
            | nil => rw [view,hs] at eq; cases eq
            | cons x st =>
              rw [view,hs,List.map_cons] at eq
              exact ⟨x,by rw [hs]; rfl,by rw [(List.cons.inj eq).1]; exact opens⟩
          · exact opens
        have on := base (cd := cd) (s := s) dec shut
        rw [segment] at model
        generalize execI cd.toCall (bytes e.code) i (e.pc+n) (view e) = action at effect on
        cases effect with
        | done hout =>
          rename_i o
          rw [show EVM.step cd (bytes e.code) (state e s) = .exit (.done (EVM.ended s o)) from on] at model
          cases model
          rw [stopped tail hout.halted]
          have w := World.move (e := e) (f := f) h.world (congrArg Prod.fst keep)
          have last : Quiet e f := .next live hs .refl
          cases o <;> first | exact ⟨last,hout,w,congrArg (·.2.2) keep⟩ | exact ⟨last,hout⟩
        | next nextRel code msg =>
          have w := World.move (e := e) (f := f) h.world (congrArg Prod.fst keep)
          rw [← msg] at w
          have ret : f.returnData = e.returnData := congrArg (·.2.1) keep
          have rel' : StateRel (view f) f := nextRel.machine ▸ nextRel
          obtain ⟨buffer,same,on⟩ := on
          cases same hi
          rw [on,nextRel.machine,← ret] at model
          exact go (s' := s) ⟨rel',h.env.move msg,w,rfl⟩ code msg model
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
        cases ext : EVM.fetch (bytes e.code) e.pc with
        | none =>
          rw [segment,EVM.step,show EVM.fetch (bytes e.code) (state e s).pc = _ from ext] at model
          cases model
        | some pair =>
          obtain ⟨op,n⟩ := pair
          obtain ⟨ext,away | ⟨tag,ht⟩⟩ := op_cases dec ext
          case inl =>
            simp only [far,List.mem_cons,List.not_mem_nil,or_false] at away
            rcases away with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · rw [gas_dispatch ext] at hs
              cases hr : readGas e <;> rw [hr] at hs <;> cases hs
            · obtain ⟨o,went,dynamic⟩ := ran (call_dispatch ext ▸ hs)
              exact meets here tail lives mute (went.meets h (show At .call e from ext) (by decide) dynamic)
            · obtain ⟨o,went,dynamic⟩ := ran (callcode_dispatch ext ▸ hs)
              exact meets here tail lives mute (went.meets h (show At .callcode e from ext) (by decide) dynamic)
            · obtain ⟨o,went,dynamic⟩ := ran (delegate_dispatch ext ▸ hs)
              exact meets here tail lives mute (went.meets h (show At .delegatecall e from ext) (by decide) dynamic)
            · rw [balance_dispatch ext] at hs
              cases hr : balanceStep e <;> rw [hr] at hs <;> cases hs
            · rw [size_dispatch ext] at hs
              cases hr : extcodesizeStep e <;> rw [hr] at hs <;> cases hs
            · rw [hash_dispatch ext] at hs
              cases hr : extcodehashStep e <;> rw [hr] at hs <;> cases hs
            · rw [destroy_dispatch ext] at hs
              cases hr : selfdestructStep fork e <;> rw [hr] at hs <;> cases hs
            · obtain ⟨o,made,salted⟩ := made (create_dispatch ext ▸ hs)
              exact meets here tail lives mute (.inr (made.meets h alive (at_make salted ext)
                (sized (two := false) small rel.running vis ext made)))
            · obtain ⟨o,made,salted⟩ := made (create2_dispatch ext ▸ hs)
              exact meets here tail lives mute (.inr (made.meets h alive (at_make salted ext)
                (sized (two := true) small rel.running vis ext made)))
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
          have cont := closed_child (cd := cd) (s := s) rel p body target closed (fuel := fuel)
            (callee_answers h hc p body target fun ordinary sub loop err out own ans next run =>
              have deep := Visit.enter vis live closed hs body ordinary loop err out
              closed_agrees (cd := EVM.callee cd _ _ _ _) (inside sub ordinary loop err out) (fun hm _ _ v => (paid hm).1 (deep.trans v))
                (fun hm _ _ _ v => guarded hm (deep.trans v)) fuel rfl rfl next rfl .start loop (by rwa [← err]) run)
          obtain ⟨nextRel,code,message⟩ := resume_sim rel p back
          have done (safe : effects child = effects (initial c msg))
              (run : segment cd (bytes e.code) fuel (EVM.frame (a.after e child) s (bytes child.output)) = some b) :
              Stops cd root e result b := by
            obtain ⟨keep,ret⟩ := resume_effects hc p back safe
            have w := World.move (e := e) (f := f) h.world keep
            rw [← message] at w
            rw [nextRel.machine,← code,← ret] at run
            refine .before (.child live hs p.static closed body back .refl) code message ?_
            exact ih (s := s) (by rw [message]; exact apart)
              ⟨(show StateRel (view f) f from nextRel.machine ▸ nextRel),h.env.move message,w,rfl⟩
              (by rw [message]; exact lives)
              (mute (nextRel.machine ▸ nextRel).running) (.resume vis live hs body back tail) tail run
          dsimp only at cont
          rw [segment] at model
          rcases cont with stuck | ⟨eq,safe⟩ | ⟨input,code',k',eq,ends⟩
          · rw [stuck] at model; cases model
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

namespace Osaka.Tx
open EthLib.Base EthLib.Execution.Evm EthLib.Execution.State Tarn.Tx
open Tarn hiding Address U256 Bytes32
open EVM (segment From Boundary)

variable {fork : Fork} {Meter : Type} [GasMeter Meter] [LawfulGasMeter Meter] [Exact Meter]
  [Late fork] [Metered fork Meter]

variable {cd : TxCall} {s : Own} {msg : Message fork} {t : TransactionState} {u : Substate}
  {g : Nat} {z : Evm fork Meter} {code : List Nat} {out : Run}

variable {root result e : Evm fork Meter}

theorem from_agrees {mode : Bool} (matchingEnv : Matches cd.chain root result mode)
    (paid : mode = true → Funded root result)
    (guarded : mode = false → Discipline root result)
    (goal : mode = true ∨ result.error = none) (small : SmallInit root result)
    (apart : Apart fork e.message.currentTarget)
    (h : Rel cd (state e s) e) (alive : Occupied e.message.currentTarget e.state)
    (silent : e.output = .empty) (vis : Visit root result e result) (loop : RunsFrame e result)
    (model : From cd (bytes e.code) (state e s) out) : Agree e result out := by
  induction out generalizing e s with
  | ask q own next ih =>
    rw [From] at model
    obtain ⟨fuel,k,run,rest⟩ := model
    obtain ⟨a,f,ans,s',path,w,answered,eq,rel,code,msg,alive,silent,vis,tail⟩ :=
      segment_agrees matchingEnv paid guarded goal small fuel apart h alive silent vis loop run
    exact ⟨a,f,ans,path,w,answered,msg,ih ans (by rw [msg]; exact apart) rel alive silent vis tail
      (code ▸ eq ▸ rest ans)⟩
  | _ =>
    rw [From] at model
    obtain ⟨fuel,run⟩ := model
    exact segment_agrees matchingEnv paid guarded goal small fuel apart h alive silent vis loop run

structure Execution (cd : TxCall) (s : Own) (code : List Nat) (msg : Message fork)
    (t : TransactionState) (u : Substate) (g : Nat) (z : Evm fork Meter) (mode : Bool) : Prop where
  bytesEq : code = bytes msg.code
  env : Env cd (start (Meter := Meter) msg t u g)
  world : World msg.currentTarget s t u
  eth : Executes msg t u g z
  matchingEnv : Matches cd.chain (start msg t u g) z mode
  /-- A deployed contract has code. One being created has a nonce. -/
  alive : Occupied msg.currentTarget t

theorem lift_segment {mode : Bool} (ex : Execution cd s code msg t u g z mode)
    (model : Tarn.Tx.Runs cd s code out)
    (paid : mode = true → Funded (start (Meter := Meter) msg t u g) z)
    (guarded : mode = false → Discipline (start (Meter := Meter) msg t u g) z)
    (goal : mode = true ∨ z.error = none) (small : SmallInit (start (Meter := Meter) msg t u g) z)
    [apart : Apart fork msg.currentTarget] :
    Agree (start msg t u g) z out := by
  have init : StateRel fresh (start (Meter := Meter) msg t u g) := start_rel ..
  have rel : Rel cd (state (start (Meter := Meter) msg t u g) s) (start (Meter := Meter) msg t u g) :=
    ⟨(show StateRel (view _) _ from init.machine ▸ init),ex.env,ex.world,rfl⟩
  change From cd code (EVM.frame fresh s []) out at model
  rw [ex.bytesEq,init.machine] at model
  exact from_agrees ex.matchingEnv paid guarded goal small apart rel ex.alive rfl .start
    ⟨g,start_held ..,ex.eth⟩ model

/-- A run whose frames are all paid ends as the model says, whatever the end. -/
theorem runs_refines_ethlib [Apart fork msg.currentTarget] (ex : Execution cd s code msg t u g z true)
    (model : Tarn.Tx.Runs cd s code out) (small : SmallInit (start msg t u g) z)
    (paid : Funded (start msg t u g) z) : Agree (start msg t u g) z out :=
  lift_segment ex model (fun _ => paid) (by intro h; cases h) (.inl rfl) small

/-- A run that succeeds does as the model says, with any amount of gas. -/
theorem no_oog_forgery [Apart fork msg.currentTarget] (ex : Execution cd s code msg t u g z false)
    (model : Tarn.Tx.Runs cd s code out) (small : SmallInit (start msg t u g) z)
    (guarded : Discipline (start msg t u g) z) (success : z.error = none) :
    Agree (start msg t u g) z out :=
  lift_segment ex model (by intro h; cases h) (fun _ => guarded) (.inr success) small

theorem runs_refines_ethlib_fusaka {msg : Msg} {z : Frame}
    (ex : Execution cd s code msg t u g z true) (model : Tarn.Tx.Runs cd s code out)
    (paid : Funded (start msg t u g) z) : Agree (start msg t u g) z out :=
  runs_refines_ethlib ex model .osaka paid

theorem no_oog_forgery_under_arbitrary_gas {msg : Msg} {z : Frame}
    (ex : Execution cd s code msg t u g z false) (model : Tarn.Tx.Runs cd s code out)
    (guarded : Discipline (start msg t u g) z) (success : z.error = none) :
    Agree (start msg t u g) z out :=
  no_oog_forgery ex model .osaka guarded success

/-- The same under Glamsterdam, with the state gas of EIP-8037 in a reservoir
    of its own. The system address logs each move of ether, so the logs of the
    account are its own only where it is another. -/
theorem runs_refines_ethlib_glamsterdam {msg : Glamsterdam.Msg} {z : Glamsterdam.Frame}
    (ex : Execution cd s code msg t u g z true) (model : Tarn.Tx.Runs cd s code out)
    (apart : msg.currentTarget ≠ SYSTEM_ADDRESS) (small : SmallInit (start msg t u g) z)
    (paid : Funded (start msg t u g) z) : Agree (start msg t u g) z out :=
  have : Apart .glamsterdam msg.currentTarget := ⟨fun _ => apart⟩
  runs_refines_ethlib ex model small paid

theorem no_oog_forgery_under_arbitrary_gas_glamsterdam
    {msg : Glamsterdam.Msg} {z : Glamsterdam.Frame}
    (ex : Execution cd s code msg t u g z false) (model : Tarn.Tx.Runs cd s code out)
    (apart : msg.currentTarget ≠ SYSTEM_ADDRESS) (small : SmallInit (start msg t u g) z)
    (guarded : Discipline (start msg t u g) z) (success : z.error = none) :
    Agree (start msg t u g) z out :=
  have : Apart .glamsterdam msg.currentTarget := ⟨fun _ => apart⟩
  no_oog_forgery ex model small guarded success

/-- A run that the model halts does not succeed, at either fork. -/
theorem halt_rejected_at [Apart fork msg.currentTarget] (ex : Execution cd s code msg t u g z false)
    (model : Tarn.Tx.Runs cd s code .halts) (small : SmallInit (start msg t u g) z)
    (guarded : Discipline (start msg t u g) z) : z.error ≠ none := fun ok =>
  (no_oog_forgery ex model small guarded ok).2 ok

theorem halt_rejected {msg : Msg} {z : Frame} (ex : Execution cd s code msg t u g z false)
    (model : Tarn.Tx.Runs cd s code .halts) (guarded : Discipline (start msg t u g) z) :
    z.error ≠ none :=
  halt_rejected_at ex model .osaka guarded

theorem halt_rejected_glamsterdam {msg : Glamsterdam.Msg} {z : Glamsterdam.Frame}
    (ex : Execution cd s code msg t u g z false) (model : Tarn.Tx.Runs cd s code .halts)
    (apart : msg.currentTarget ≠ SYSTEM_ADDRESS) (small : SmallInit (start msg t u g) z)
    (guarded : Discipline (start msg t u g) z) : z.error ≠ none :=
  have : Apart .glamsterdam msg.currentTarget := ⟨fun _ => apart⟩
  halt_rejected_at ex model small guarded

-- The raw failed frame can still contain tentative writes and logs.
def NoCommit (before : TransactionState) (parent : Evm fork Meter) (failed : Evm fork Meter) : Prop :=
  let after := incorporateChild fork parent (rollbackOnError before failed)
  after.state.storageWrites = before.storageWrites ∧
  after.state.storageClears = before.storageClears ∧
  after.state.accountWrites = before.accountWrites ∧
  after.state.transientStorage = before.transientStorage ∧
  after.substate.logs = parent.substate.logs

theorem rollback (parent : Evm fork Meter) (before : TransactionState) (bad : z.error ≠ none) :
    NoCommit before parent z := by
  cases he : z.error with
  | none => contradiction
  | some err => simp [NoCommit,rollbackOnError,he,incorporateChild,TransactionState.restoreTxState]

theorem zero_status_no_commit {root result e f : Evm fork Meter}
    (guarded : Discipline root result) (vis : Visit root result e z)
    (live : e.running = true) (dec : Sealed e) (after : AfterCall e f)
    (tail : RunsFrame f z) (zero : f.stack.val.head? = some 0)
    (parent : Evm fork Meter) (before : TransactionState) :
    NoCommit before parent z :=
  rollback parent before (guarded vis live dec after tail zero)

end Osaka.Tx

namespace Osaka.Tx
open EthLib.Base (Fork)
open EthLib.Execution.Evm EthLib.Execution.State Tarn.Tx

variable {fork : Fork} {Meter : Type} [GasMeter Meter] [LawfulGasMeter Meter] [Exact Meter]
  [Late fork] [Metered fork Meter]

theorem child_oog_no_commit {root result e z c child f : Evm fork Meter} {msg : Message fork}
    {a : Args} {k : Resume fork Meter} (guarded : Discipline root result)
    (vis : Visit root result e z) (live : e.running = true) (dec : Sealed e)
    (hc : callStep .staticcall e = .ok (.child c msg k)) (p : Prepared e c msg k a)
    (body : ChildRun c msg child) (oog : child.error = some .outOfGas)
    (back : k child = .ok f) (tail : RunsFrame f z)
    (parent : Evm fork Meter) (before : TransactionState) :
    NoCommit before parent z :=
  zero_status_no_commit guarded vis live dec (.resumed hc body back) tail
    (failed_resume p back (by rw [oog]; simp)) parent before

theorem static_no_commit {e z : Evm fork Meter} {cd : TxCall} {s : Own}
    {op : Tarn.EVM.Instr} {tag : Opcode} (h : Rel cd (state e s) e)
    (static : cd.static = true) (write : Protected op)
    (dec : Fetches e op) (supported : localOp op = some tag)
    (loop : RunsFrame e z) (parent : Evm fork Meter) (before : TransactionState) :
    Exceptional z ∧ NoCommit before parent z := by
  suffices bad : Exceptional z from ⟨bad,rollback parent before bad.failed⟩
  obtain ⟨run,sim,eq⟩ := extension_step dec supported
  have reject (f : Evm fork Meter) (hr : run e = .ok f) (tail : RunsFrame f z) : Exceptional z := by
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
