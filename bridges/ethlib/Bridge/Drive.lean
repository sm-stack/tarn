/- A concrete run, written as a chain of single steps, and what the bridge
   assumes of it. Only for examples: a chain has no precompile, message with
   value or exceptional halt, and no STATICCALL.
   Prove each step by itself. The kernel cannot evaluate a whole run in a
   reasonable amount of memory. -/
import Bridge.Scan
import Tarn.Surface.Read.Link

namespace Osaka.Tx.Drive
open EthLib.Base EthLib.Execution.Evm EthLib.Execution.State Tarn.Tx
open Tarn hiding Address U256 Bytes32

variable {fork : Fork} {Meter : Type} [GasMeter Meter] [LawfulGasMeter Meter] [Exact Meter]
  [Late fork] [Metered fork Meter]

/-- A message that a chain can contain. -/
def plain (msg : Message fork) : Bool :=
  msg.target.isSome && msg.value == 0 && (precompileAddress fork msg).isNone

/-- A creation that a chain can contain. -/
def born (msg : Message fork) : Bool :=
  msg.target.isNone && msg.value == 0 && (precompileAddress fork msg).isNone

/-- The first frame of the initcode. -/
def begins (c : Evm fork Meter) (msg : Message fork) : Evm fork Meter :=
  match prepareCreation fork c.state msg.currentTarget with
  | .ok q => start msg q c.substate.child msg.gas
  | _ => c

/-- What a creation leaves, whose initcode ended as `y`. -/
def made (c : Evm fork Meter) (msg : Message fork) (y : Evm fork Meter) : Except EvmError (Evm fork Meter) :=
  match prepareCreation fork c.state msg.currentTarget with
  | .ok q => depositCode fork c.state (rollbackOnError q y)
  | .error err => .error err

/-- From Glamsterdam, a creation here is within the limit of the model. -/
def slight (e : Evm fork Meter) : Bool :=
  !decide (.glamsterdam ≤ fork) || match EVM.fetch (bytes e.code) e.pc with
    | some (.create,_) | some (.create2,_) => (e.stack.val[2]?).all fun len => Nat.ble len.toNat 49152
    | _ => true

/-- No STATICCALL. All other code is a question when the chain function is
    empty, and then nothing is left to assume of it. -/
def calm (e : Evm fork Meter) : Bool :=
  !e.running || (match decode (Tarn.drop e.pc (bytes e.code)) with
    | some (.staticcall,_) => false
    | _ => true) && slight e

private theorem calm_at {e : Evm fork Meter} (h : calm e = true) (live : e.running = true) : ¬ AtCall e := by
  unfold calm at h
  rw [live] at h
  intro eq; unfold AtCall at eq; rw [eq] at h; cases h

private theorem slight_at {e : Evm fork Meter} (h : calm e = true) (live : e.running = true) : slight e = true := by
  unfold calm at h
  rw [live] at h
  exact (Bool.and_eq_true_iff.mp h).2

/-- The run from `e` ends in `z`. `H` holds of every message in it. -/
inductive Trace (H : Message fork → Prop) : Evm fork Meter → Evm fork Meter → Prop where
  | stop {e : Evm fork Meter} (halt : e.running = false) : Trace H e e
  | next {e f z : Evm fork Meter} (live : e.running = true) (quiet : calm e = true)
      (hs : EthLib.Execution.Evm.step fork e = .ok (.next f)) (clean : f.error = none)
      (rest : Trace H f z) : Trace H e z
  | call {e c y g z : Evm fork Meter} {msg k} (live : e.running = true) (quiet : calm e = true)
      (hs : EthLib.Execution.Evm.step fork e = .ok (.child c msg k)) (p : plain msg = true)
      (holds : H msg) (body : Trace H (initial c msg) y) (back : k (rollbackOnError c.state y) = .ok g)
      (rest : Trace H g z) : Trace H e z
  | make {e c y child g z : Evm fork Meter} {msg k} (live : e.running = true) (quiet : calm e = true)
      (hs : EthLib.Execution.Evm.step fork e = .ok (.child c msg k)) (p : born msg = true)
      (holds : H msg) (body : Trace H (begins c msg) y) (deposit : made c msg y = .ok child)
      (back : k child = .ok g) (rest : Trace H g z) : Trace H e z

variable {H : Message fork → Prop}

private theorem plain_iff {msg : Message fork} (h : plain msg = true) :
    msg.target.isSome = true ∧ msg.value = 0 ∧ precompileAddress fork msg = none := by
  simpa [plain,and_assoc] using h

private theorem child_run {c f : Evm fork Meter} {msg : Message fork} (p : plain msg = true)
    (run : ∀ b h, execute b (initial c msg) h = .ok f) (b : Nat) (h : msg.gas < b) :
    Subtype.val <$> children b c msg h = .ok (rollbackOnError c.state f) := by
  obtain ⟨target,value,ordinary⟩ := plain_iff p
  have run := run msg.gas (start_held ..)
  unfold children
  cases ht : msg.target with
  | none => simp [ht] at target
  | some a =>
    simp only [processMessage]
    rw [processMessageWith.eq_1]
    simp only [value,ne_eq,not_true_eq_false,and_false,↓reduceIte,Pure.pure,Except.pure,
      bindOk,ordinary,startState,Late.merged]
    generalize hr : runFrameWith (M := Except EvmError) (fork := fork) (Meter := Meter) _ _ _ _ _ _ _ = result
    have eq : Subtype.val <$> result = .ok f := by rw [← hr]; exact run
    cases result with
    | error => cases eq
    | ok g => cases eq; rfl

private theorem born_iff {msg : Message fork} (h : born msg = true) :
    msg.target = none ∧ msg.value = 0 ∧ precompileAddress fork msg = none := by
  simpa [born,and_assoc] using h

private theorem made_parts {c y child : Evm fork Meter} {msg : Message fork} (h : made c msg y = .ok child) :
    ∃ q, prepareCreation fork c.state msg.currentTarget = .ok q ∧
      begins c msg = start msg q c.substate.child msg.gas ∧
      depositCode fork c.state (rollbackOnError q y) = .ok child := by
  unfold made at h
  unfold begins
  split at h
  · rename_i q prep; rw [prep]; exact ⟨q,rfl,rfl,h⟩
  · cases h

private theorem make_run {c y child : Evm fork Meter} {msg : Message fork} (p : born msg = true)
    (run : ∀ b h, execute b (begins c msg) h = .ok y) (deposit : made c msg y = .ok child)
    (b : Nat) (h : msg.gas < b) : Subtype.val <$> children b c msg h = .ok child := by
  obtain ⟨target,value,ordinary⟩ := born_iff p
  obtain ⟨q,prep,eq,dep⟩ := made_parts deposit
  rw [eq] at run
  obtain ⟨held,run⟩ := creation_runs value ordinary prep (run msg.gas (start_held ..)) dep
  unfold children
  simp only [target,run]
  rfl

theorem Trace.runs {e z : Evm fork Meter} (tr : Trace H e z) : ∀ b h, execute b e h = .ok z := by
  induction tr with
  | stop halt =>
    intro b h
    unfold execute runFrame
    rw [runFrameWith.eq_1,dite_eq_right (by simp [halt])]
    rfl
  | next live _ hs _ _ ih =>
    intro b h
    unfold execute runFrame
    rw [runFrameWith.eq_1,dite_eq_left live]
    split
    · rename_i he; rw [hs] at he; cases he
    · rename_i he; rw [hs] at he; cases he; exact ih _ _
    · rename_i he; rw [hs] at he; cases he
  | @call e c y g z msg k live _ hs p _ _ back _ inner ih =>
    intro b h
    unfold execute runFrame
    rw [runFrameWith.eq_1,dite_eq_left live]
    split
    · rename_i he; rw [hs] at he; cases he
    · rename_i he; rw [hs] at he; cases he
    · rename_i he
      rw [hs] at he; cases he
      have lt := Nat.lt_of_lt_of_le (step_decreases _ live hs).1 h
      have body := child_run p inner b lt
      cases hc : children b c msg lt with
      | error => rw [hc] at body; cases body
      | ok child =>
        obtain ⟨child,held⟩ := child
        rw [hc] at body
        have eq : child = rollbackOnError c.state y := Except.ok.inj body
        subst eq
        simp only [hc,bindOk]
        split
        · rename_i he; rw [back] at he; cases he
        · rename_i he; rw [back] at he; cases he; exact ih _ _
  | @make e c y ch g z msg k live _ hs p _ _ dep back _ inner ih =>
    intro b h
    unfold execute runFrame
    rw [runFrameWith.eq_1,dite_eq_left live]
    split
    · rename_i he; rw [hs] at he; cases he
    · rename_i he; rw [hs] at he; cases he
    · rename_i he
      rw [hs] at he; cases he
      have lt := Nat.lt_of_lt_of_le (step_decreases _ live hs).1 h
      have body := make_run p inner dep b lt
      cases hc : children b c msg lt with
      | error => rw [hc] at body; cases body
      | ok child =>
        obtain ⟨child,held⟩ := child
        rw [hc] at body
        have eq : child = ch := Except.ok.inj body
        subst eq
        simp only [hc,bindOk]
        split
        · rename_i he; rw [back] at he; cases he
        · rename_i he; rw [back] at he; cases he; exact ih _ _

theorem Trace.only {e z y : Evm fork Meter} (tr : Trace H e z) (run : RunsFrame e y) : y = z := by
  obtain ⟨b,h,run⟩ := run
  exact Except.ok.inj (run.symm.trans (tr.runs b h))

private theorem child_only {c y child : Evm fork Meter} {msg : Message fork} (p : plain msg = true)
    (tr : Trace H (initial c msg) y) (run : ChildRun c msg child) :
    child = rollbackOnError c.state y := by
  obtain ⟨b,h,run⟩ := run
  exact Except.ok.inj (run.symm.trans (child_run p tr.runs b h))

private theorem make_only {c y child child' : Evm fork Meter} {msg : Message fork} (p : born msg = true)
    (tr : Trace H (begins c msg) y) (dep : made c msg y = .ok child') (run : ChildRun c msg child) :
    child = child' := by
  obtain ⟨b,h,run⟩ := run
  exact Except.ok.inj (run.symm.trans (make_run p tr.runs dep b h))

private theorem visited {root z e y : Evm fork Meter} (tr : Trace H root z) (vis : Visit root z e y) :
    Trace H e z := by
  induction vis with
  | start => exact tr
  | next _ live hs _ ih =>
    cases ih with
    | stop halt => rw [live] at halt; cases halt
    | next _ _ hs' _ rest => rw [hs] at hs'; cases hs'; exact rest
    | call _ _ hs' | make _ _ hs' => rw [hs] at hs'; cases hs'
  | resume _ live hs body back _ ih =>
    cases ih with
    | stop halt => rw [live] at halt; cases halt
    | next _ _ hs' => rw [hs] at hs'; cases hs'
    | call _ _ hs' p _ body' back' rest =>
      rw [hs] at hs'; cases hs'
      cases child_only p body' body
      rw [back] at back'; cases back'
      exact rest
    | make _ _ hs' p _ body' dep back' rest =>
      rw [hs] at hs'; cases hs'
      cases make_only p body' dep body
      rw [back] at back'; cases back'
      exact rest
  | enter _ live closed _ _ _ _ _ _ ih =>
    cases ih with
    | stop halt => rw [live] at halt; cases halt
    | next _ quiet | call _ quiet | make _ quiet => exact absurd closed.1 (calm_at quiet live)

private theorem visited_calm {root z e y : Evm fork Meter} (tr : Trace H root z) (vis : Visit root z e y)
    (live : e.running = true) : ¬ AtCall e := by
  cases visited tr vis with
  | stop halt => rw [live] at halt; cases halt
  | next _ quiet | call _ quiet | make _ quiet => exact calm_at quiet live

/-- A chain function without code leaves every copy a question. -/
theorem Trace.matches {root z : Evm fork Meter} (tr : Trace H root z) {ch : Chain} (none : ∀ a, ch.codeAt a = [])
    (mode : Bool) : Matches ch root z mode := by
  intro e vis live _
  refine ⟨fun _ _ _ _ => ?_,fun h => absurd h.1 (visited_calm tr vis live)⟩
  cases hs : e.stack.val with
  | nil => exact .inr fun _ _ eq => by rw [hs] at eq; cases eq
  | cons x st => exact .inl ⟨x,by rw [hs]; rfl,none _⟩

theorem Trace.discipline {root z : Evm fork Meter} (tr : Trace H root z) : Discipline root z :=
  fun _ _ _ vis live closed => absurd closed.1 (visited_calm tr vis live)

theorem Trace.small {root z : Evm fork Meter} (tr : Trace H root z) : SmallInit root z := by
  intro late e vis live ext len top
  have quiet : slight e = true := by
    cases visited tr vis with
    | stop halt => rw [live] at halt; cases halt
    | next _ quiet | call _ quiet | make _ quiet => exact slight_at quiet live
  unfold slight at quiet
  rw [decide_eq_true late] at quiet
  rcases ext with ext | ext <;> unfold Fetches at ext <;> rw [ext,top] at quiet <;>
    exact Nat.le_of_ble_eq_true quiet

theorem Trace.funded {root z : Evm fork Meter} (tr : Trace H root z) : Funded root z := by
  refine ⟨fun e y vis live => ⟨fun err bad => ?_,fun c msg k child err hs run bad => ?_,fun closed =>
    absurd closed.1 (visited_calm tr vis live)⟩,fun e f vis live _ hs => ?_⟩
  all_goals cases visited tr vis with
    | stop halt => rw [live] at halt; cases halt
    | next _ _ hs' clean => _
    | call _ _ hs' p _ body back => _
    | make _ _ hs' p _ body dep back => _
  · rw [hs'] at bad; cases bad
  · rw [hs'] at bad; cases bad
  · rw [hs'] at bad; cases bad
  · rw [hs'] at hs; cases hs
  · rw [hs'] at hs; cases hs
    rw [child_only p body run,back] at bad; cases bad
  · rw [hs'] at hs; cases hs
    rw [make_only p body dep run,back] at bad; cases bad
  · rw [hs'] at hs; cases hs; exact clean
  · rw [hs'] at hs; cases hs
  · rw [hs'] at hs; cases hs

private theorem enters_only {c s : Evm fork Meter} {msg : Message fork} (p : plain msg = true) (h : Enters c msg s) :
    s = initial c msg := by
  obtain ⟨target,value,_⟩ := plain_iff p
  cases h with
  | call _ _ opens =>
    cases opens with
    | moved move => exact absurd value move.2
    | kept _ st sub => rw [st,sub]; rfl
  | create none => rw [none] at target; cases target

private theorem enters_born {c s y child : Evm fork Meter} {msg : Message fork} (p : born msg = true)
    (dep : made c msg y = .ok child) (h : Enters c msg s) : s = begins c msg := by
  obtain ⟨target,value,_⟩ := born_iff p
  obtain ⟨q,prep,eq,_⟩ := made_parts dep
  cases h with
  | call some => rw [target] at some; cases some
  | create _ _ prep' opens =>
    rw [prep] at prep'; cases prep'
    cases opens with
    | moved move => exact absurd value move.2
    | kept _ st sub => rw [st,sub,eq]

/-- A message inside a chain is one of its two kinds, with a chain of its own. -/
private def Chained (H : Message fork → Prop) (c : Evm fork Meter) (msg : Message fork) : Prop :=
  H msg ∧ (plain msg = true ∧ (∃ y, Trace H (initial c msg) y) ∨
    born msg = true ∧ ∃ y child, made c msg y = .ok child ∧ Trace H (begins c msg) y)

private theorem Chained.enters {c s : Evm fork Meter} {msg : Message fork} (h : Chained H c msg)
    (g : Enters c msg s) :
    ∃ y, Trace H s y := by
  rcases h.2 with ⟨p,y,tr⟩ | ⟨p,y,_,dep,tr⟩
  · rw [enters_only p g]; exact ⟨y,tr⟩
  · rw [enters_born p dep g]; exact ⟨y,tr⟩

/-- A frame that the run passes has the rest of the chain. -/
theorem Trace.at {root z a : Evm fork Meter} (tr : Trace H root z) (path : Reach root a) : Trace H a z := by
  induction path with
  | refl => exact tr
  | next live hs _ ih =>
    cases tr with
    | stop halt => rw [live] at halt; cases halt
    | next _ _ hs' _ rest => rw [hs] at hs'; cases hs'; exact ih rest
    | call _ _ hs' | make _ _ hs' => rw [hs] at hs'; cases hs'
  | child live hs body back _ ih =>
    cases tr with
    | stop halt => rw [live] at halt; cases halt
    | next _ _ hs' => rw [hs] at hs'; cases hs'
    | call _ _ hs' p _ body' back' rest =>
      rw [hs] at hs'; cases hs'
      cases child_only p body' body
      rw [back] at back'; cases back'
      exact ih rest
    | make _ _ hs' p _ body' dep back' rest =>
      rw [hs] at hs'; cases hs'
      cases make_only p body' dep body
      rw [back] at back'; cases back'
      exact ih rest

private theorem sent_in {e z c : Evm fork Meter} {msg : Message fork} (tr : Trace H e z) (h : Sent e c msg) :
    Chained H c msg := by
  induction h with
  | here live hs =>
    cases tr with
    | stop halt => rw [live] at halt; cases halt
    | next _ _ hs' => rw [hs] at hs'; cases hs'
    | call _ _ hs' p holds body => rw [hs] at hs'; cases hs'; exact ⟨holds,.inl ⟨p,_,body⟩⟩
    | make _ _ hs' p holds body dep => rw [hs] at hs'; cases hs'; exact ⟨holds,.inr ⟨p,_,_,dep,body⟩⟩
  | next live hs _ ih => exact ih (tr.at (.next live hs .refl))
  | later live hs body back _ ih => exact ih (tr.at (.child live hs body back .refl))

/-- Every message back to `b` in this run is faithful, if it has the code. -/
theorem Trace.faithful {root z : Evm fork Meter} {code : List Nat} {b : Address}
    (tr : Trace (fun msg => msg.currentTarget = b → code = bytes msg.code) root z)
    {c c' : Evm fork Meter} {msg msg' : Message fork} (sent : Sent root c msg) (inner : Inner c msg c' msg')
    (aim : Aimed b c' msg') : Faithful (fun _ => True) code c' msg' := by
  have known := sent_in tr sent
  clear sent
  induction inner with
  | self =>
    obtain ⟨_,_,_,_,launch,_⟩ := aim.2
    rcases known.2 with ⟨p,y,tr⟩ | ⟨p,_⟩
    case inr => cases launch.target.symm.trans (born_iff p).1
    refine ⟨(plain_iff p).2.2,known.1 aim.1,fun s enters => ?_⟩
    rw [enters_only p enters]
    refine ⟨callOf _,env _ _ _ _,trivial,fun z run => ?_⟩
    rw [tr.only run]
    exact ⟨tr.matches (fun _ => rfl) _,tr.discipline,tr.small⟩
  | deeper enters sent _ ih =>
    obtain ⟨_,tr⟩ := known.enters enters
    exact ih aim (sent_in tr sent)

/-- What `factory_installs` assumes of the initcode's own frame. -/
theorem Trace.builds {e z c : Evm fork Meter} {msg : Message fork} {k : Resume fork Meter} (tr : Trace H e z)
    (live : e.running = true)
    (hs : EthLib.Execution.Evm.step fork e = .ok (.child c msg k)) (new : msg.target = none) :
    Builds c msg := by
  intro q prep
  rcases (sent_in tr (.here live hs)).2 with ⟨p,_⟩ | ⟨p,y,_,dep,tr⟩
  · have := (plain_iff p).1; rw [new] at this; cases this
  obtain ⟨q',prep',eq,_⟩ := made_parts dep
  rw [prep] at prep'; cases prep'
  rw [eq] at tr
  refine ⟨callOf _,env _ _ _ _,fun z run => ?_⟩
  rw [tr.only run]
  exact ⟨tr.matches (fun _ => rfl) _,tr.discipline,tr.small⟩

/-- The hypotheses about the start of a frame, from its chain. -/
theorem Trace.execution {code : List Nat} {msg : Message fork} {t : TransactionState} {u : Substate} {g : Nat}
    {z : Evm fork Meter} {s : Own} (tr : Trace H (start msg t u g) z) (same : code = bytes msg.code)
    (world : World msg.currentTarget s t u) (alive : Occupied msg.currentTarget t) (mode : Bool) :
    Execution (callOf msg) s code msg t u g z mode :=
  ⟨same,env msg t u g,world,tr.runs _ _,tr.matches (fun _ => rfl) _,alive⟩

/-- The same frame with another counter, stack and meter. -/
def move (e : Evm fork Meter) (pc : Nat) (st : List U256) (gas : Meter) : Evm fork Meter :=
  {e with pc := pc, stack := if h : st.length ≤ 1024 then ⟨st,h⟩ else e.stack, gas := gas}

/-- The next frame. What a step writes stays unevaluated behind this name. -/
def after (e : Evm fork Meter) : Evm fork Meter :=
  match EthLib.Execution.Evm.step fork e with
  | .ok (.next f) => f
  | _ => e

/-- `move` with the three as one value. -/
def put (e : Evm fork Meter) (p : Nat × List U256 × Meter) : Evm fork Meter := move e p.1 p.2.1 p.2.2

def good (e f : Evm fork Meter) : Bool := e.running && calm e && f.error.isNone

/-- One step of a chain, as a single equation for the kernel. -/
theorem Trace.hop {e f z : Evm fork Meter}
    (h : (good e f,EthLib.Execution.Evm.step fork e) = (true,.ok (.next f))) (rest : Trace H f z) :
    Trace H e z := by
  simp only [Prod.mk.injEq,good,Bool.and_eq_true,Option.isNone_iff_eq_none] at h
  exact .next h.1.1.1 h.1.1.2 h.2 h.1.2 rest

/-- One step to a frame that keeps its name `after e`. -/
def goes (e : Evm fork Meter) : Bool :=
  match EthLib.Execution.Evm.step fork e with | .ok (.next f) => good e f | _ => false

theorem Trace.skip {e z : Evm fork Meter} (h : goes e = true) (rest : Trace H (after e) z) : Trace H e z := by
  unfold goes at h
  split at h
  · rename_i f eq
    have same : after e = f := by unfold after; rw [eq]
    rw [same] at rest
    exact .hop (Prod.ext h eq) rest
  · cases h

/-- The last step. -/
theorem Trace.last {e : Evm fork Meter} (h : (goes e && !(after e).running) = true) : Trace H e (after e) := by
  simp only [Bool.and_eq_true,Bool.not_eq_true'] at h
  exact .skip h.1 (.stop h.2)

/-- The caller while it waits, the message it sends and how it goes on. -/
def waits (e : Evm fork Meter) : Evm fork Meter :=
  match EthLib.Execution.Evm.step fork e with | .ok (.child c _ _) => c | _ => e
def sends (e : Evm fork Meter) : Message fork :=
  match EthLib.Execution.Evm.step fork e with | .ok (.child _ m _) => m | _ => e.message
def resumes (e : Evm fork Meter) : Resume fork Meter :=
  match EthLib.Execution.Evm.step fork e with | .ok (.child _ _ k) => k | _ => fun _ => .ok e
def calls (e : Evm fork Meter) : Bool :=
  e.running && calm e && plain (sends e) &&
    match EthLib.Execution.Evm.step fork e with | .ok (.child ..) => true | _ => false

/-- The first frame of the message that `e` sends. -/
def inside (e : Evm fork Meter) : Evm fork Meter := initial (waits e) (sends e)

/-- The caller after the message, whose last frame is `y`. -/
def back (e y : Evm fork Meter) : Evm fork Meter :=
  match resumes e (rollbackOnError (waits e).state y) with | .ok g => g | _ => e
def returns (e y : Evm fork Meter) : Bool :=
  match resumes e (rollbackOnError (waits e).state y) with | .ok _ => true | _ => false

theorem Trace.child {e y z : Evm fork Meter} (h : calls e = true) (r : returns e y = true)
    (holds : H (sends e)) (body : Trace H (inside e) y) (rest : Trace H (back e y) z) :
    Trace H e z := by
  simp only [calls,Bool.and_eq_true] at h
  obtain ⟨⟨⟨live,quiet⟩,p⟩,child⟩ := h
  have hs : EthLib.Execution.Evm.step fork e = .ok (.child (waits e) (sends e) (resumes e)) := by
    unfold waits sends resumes
    split at child
    · rename_i eq; simp only [eq]
    · cases child
  refine .call live quiet hs p holds body ?_ rest
  unfold back returns at *
  split at r
  · rename_i eq; simp only [eq]
  · cases r

/-- The same for a creation. -/
def makes (e : Evm fork Meter) : Bool :=
  e.running && calm e && born (sends e) &&
    match EthLib.Execution.Evm.step fork e with | .ok (.child ..) => true | _ => false
def opened (e : Evm fork Meter) : Evm fork Meter := begins (waits e) (sends e)
def settled (e y : Evm fork Meter) : Except EvmError (Evm fork Meter) := made (waits e) (sends e) y >>= resumes e
def leaves (e y : Evm fork Meter) : Evm fork Meter := match settled e y with | .ok g => g | _ => e

private theorem makes_step {e : Evm fork Meter} (h : makes e = true) : e.running = true ∧ calm e = true ∧
    born (sends e) = true ∧
    EthLib.Execution.Evm.step fork e = .ok (.child (waits e) (sends e) (resumes e)) := by
  simp only [makes,Bool.and_eq_true] at h
  obtain ⟨⟨⟨live,quiet⟩,p⟩,child⟩ := h
  refine ⟨live,quiet,p,?_⟩
  unfold waits sends resumes
  split at child
  · rename_i eq; simp only [eq]
  · cases child

private theorem settled_parts {e y : Evm fork Meter} (r : (settled e y).isOk = true) :
    ∃ child, made (waits e) (sends e) y = .ok child ∧ resumes e child = .ok (leaves e y) := by
  unfold leaves
  cases eq : settled e y with
  | error => rw [eq] at r; cases r
  | ok g => exact bind_ok_iff.mp eq

theorem Trace.birth {e y z : Evm fork Meter} (h : makes e = true) (r : (settled e y).isOk = true)
    (holds : H (sends e)) (body : Trace H (opened e) y) (rest : Trace H (leaves e y) z) :
    Trace H e z := by
  obtain ⟨live,quiet,p,hs⟩ := makes_step h
  obtain ⟨_,dep,back⟩ := settled_parts r
  exact .make live quiet hs p holds body dep back rest

/-- The creation of such a step, as the bridge states it. -/
theorem Trace.creates {two : Bool} {e y : Evm fork Meter} (h : makes e = true) (r : (settled e y).isOk = true)
    (body : Trace H (opened e) y) (at_ : EthLib.Execution.Evm.step fork e = createStep two e) :
    ∃ o w, Made e (leaves e y) o (some w) ∧ o.salt.isSome = two := by
  obtain ⟨_,_,p,hs⟩ := makes_step h
  obtain ⟨child,dep,back⟩ := settled_parts r
  rcases make_cases (at_ ▸ hs) with ⟨_,eq,_⟩ | ⟨_,_,eq,_⟩ | ⟨_,_,_,o,eq,starts,salted⟩ <;> cases eq
  exact ⟨o,_,.ran hs starts ⟨_,Nat.lt_succ_self _,make_run p body.runs dep _ _⟩ back,salted⟩

open Lean in
/-- `trail n : e [ps]` proves that a chain from the last frame of `ps` is one
    from `e`, where each of `ps` is a counter, a stack and a meter for `e`.
    The kernel checks each step as a theorem of its own. -/
macro "trail " n:ident " : " e:term:max " [" ps:term,+ "]" : command => do
  let ps := ps.getElems
  let mut cmds := #[]
  let mut proof ← `(tr)
  for i in (List.range ps.size).reverse do
    let name := mkIdent (n.getId.appendIndexAfter i)
    let f ← if i = 0 then pure e else `(put $e $(ps[i-1]!))
    let g ← `(put $e $(ps[i]!))
    cmds := cmds.push (← `(kernel_rfl $name :
      (good $f $g,EthLib.Execution.Evm.step _ $f) = (true,Except.ok (StepResult.next $g))))
    proof ← `(Trace.hop $name $proof)
  cmds := cmds.push (← `(theorem $n {H z}
    (tr : Trace H (put $e $(ps[ps.size-1]!)) z) : Trace H $e z := $proof))
  return ⟨mkNullNode cmds⟩

end Osaka.Tx.Drive
