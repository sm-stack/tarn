/- The messages of a run at every depth, and a rule for what they keep of
   one account `b`. Code of other accounts reaches `b` only by a message to
   it, so it is enough to know what a message to `b` keeps. -/
import Bridge.Isolate

namespace Osaka.Tx
open EthLib.Base EthLib.Execution.Evm EthLib.Execution.State
open Tarn hiding Address U256 Bytes32

variable {fork : Fork} {Meter : Type} [GasMeter Meter] [LawfulGasMeter Meter] [Exact Meter]
  [Late fork] [Metered fork Meter]

/-- The run from `e` sends `msg` and waits as `c`. -/
inductive Sent : Evm fork Meter → Evm fork Meter → Message fork → Prop where
  | here {e c : Evm fork Meter} {msg k} (live : e.running = true)
      (hs : EthLib.Execution.Evm.step fork e = .ok (.child c msg k)) : Sent e c msg
  | next {e f c : Evm fork Meter} {msg} (live : e.running = true)
      (hs : EthLib.Execution.Evm.step fork e = .ok (.next f)) (tail : Sent f c msg) : Sent e c msg
  | later {e w child f c : Evm fork Meter} {m msg k} (live : e.running = true)
      (hs : EthLib.Execution.Evm.step fork e = .ok (.child w m k))
      (body : ChildRun w m child) (back : k child = .ok f) (tail : Sent f c msg) : Sent e c msg

/-- The first frame of a message that runs code. -/
inductive Enters (c : Evm fork Meter) (msg : Message fork) : Evm fork Meter → Prop where
  | call {p v} (target : msg.target.isSome = true) (ordinary : precompileAddress fork msg = none)
      (opens : Opens msg c.state c.substate.child p v) : Enters c msg (start msg p v msg.gas)
  | create {q p v} (target : msg.target = none) (ordinary : precompileAddress fork msg = none)
      (prepared : prepareCreation fork c.state msg.currentTarget = .ok q)
      (opens : Opens msg q c.substate.child p v) : Enters c msg (start msg p v msg.gas)

/-- The messages of a message, itself and those at every depth below. -/
inductive Inner : Evm fork Meter → Message fork → Evm fork Meter → Message fork → Prop where
  | self {c msg} : Inner c msg c msg
  | deeper {c msg s c' msg' w m} (enters : Enters c msg s) (sent : Sent s c' msg')
      (inner : Inner c' msg' w m) : Inner c msg w m

theorem next_gas {e f : Evm fork Meter} (live : e.running = true)
    (hs : EthLib.Execution.Evm.step fork e = .ok (.next f)) : GasMeter.gasHeld f.gas ≤ GasMeter.gasHeld e.gas := by
  have : measure f < measure e := step_decreases _ live hs
  change 2 * GasMeter.gasHeld f.gas + f.running.toNat < 2 * GasMeter.gasHeld e.gas + e.running.toNat at this
  rw [live] at this
  simp only [Bool.toNat_true] at this
  omega

theorem back_gas {e c child f : Evm fork Meter} {msg : Message fork} {k : Resume fork Meter} (live : e.running = true)
    (hs : EthLib.Execution.Evm.step fork e = .ok (.child c msg k)) (body : ChildRun c msg child)
    (back : k child = .ok f) : GasMeter.gasHeld f.gas ≤ GasMeter.gasHeld e.gas := by
  have : measure f < measure e := (step_decreases _ live hs).2 child f body.gas back
  change 2 * GasMeter.gasHeld f.gas + f.running.toNat < 2 * GasMeter.gasHeld e.gas + e.running.toNat at this
  rw [live] at this
  simp only [Bool.toNat_true] at this
  omega

theorem Sent.gas {e c : Evm fork Meter} {msg : Message fork}
    (h : Sent e c msg) : msg.gas < GasMeter.gasHeld e.gas := by
  induction h with
  | here live hs => exact frame_gas live hs
  | next live hs _ ih => exact Nat.lt_of_lt_of_le ih (next_gas live hs)
  | later live hs body back _ ih => exact Nat.lt_of_lt_of_le ih (back_gas live hs body back)

theorem Enters.gas {c s : Evm fork Meter} {msg : Message fork}
    (h : Enters c msg s) : GasMeter.gasHeld s.gas = msg.gas := by
  cases h <;> exact LawfulGasMeter.gasHeld_start ..

/-- An ordinary call or a STATICCALL of `b`. The other two calls run code
    of the callee as `b` itself, and only `b` can make them. -/
def Aimed (b : Address) (c : Evm fork Meter) (msg : Message fork) : Prop :=
  msg.currentTarget = b ∧ ∃ kind e k o, Launch kind e c msg k o ∧ (kind = .call ∨ kind = .staticcall)

variable {ι : Type} {b : Address} {K : ι → TransactionState → Prop}
  {L : List EthLib.Execution.Blocks.Log → Prop}

/-- `K` speaks of the storage of `b` alone, and `L` of its logs. -/
structure Rule (b : Address) (K : ι → TransactionState → Prop)
    (L : List EthLib.Execution.Blocks.Log → Prop) : Prop where
  same : ∀ {i t p}, Unmoved b t p → K i t → K i p
  none : L []
  both : ∀ {l m}, L l → L m → L (l ++ m)

/-- A message keeps each `K i` that it starts from, and logs as `L` says. -/
def Fixes (b : Address) (K : ι → TransactionState → Prop)
    (L : List EthLib.Execution.Blocks.Log → Prop) (c : Evm fork Meter) (msg : Message fork)
    (child : Evm fork Meter) : Prop :=
  Spares b msg c.state → ∀ i, K i c.state →
    K i child.state ∧ (child.error = .none → L (own b child.substate))

/-- Another account's frame keeps `K` if the messages it sends do. -/
theorem run_fixes [Apart fork b] (rule : Rule b K L) {e z : Evm fork Meter} (run : RunsFrame e z)
    (ne : e.message.currentTarget ≠ b) (children : ∀ {c msg child}, Sent e c msg →
      ChildRun c msg child → (Aimed b c msg ∨ msg.currentTarget ≠ b) → Fixes b K L c msg child)
    (o : Occupied b e.state) {i : ι} (k : K i e.state) :
    K i z.state ∧ ∃ l, own b z.substate = own b e.substate ++ l ∧ L l := by
  have quiet {f : Evm fork Meter} {l} (m : Moves e f l) : own b f.substate = own b e.substate := by
    have none : l.filter (fun x => decide (x.address = b)) = [] :=
      List.filter_eq_nil_iff.mpr fun x hx => by simpa using (m.own x hx).other (Ne.symm ne)
    unfold own
    rw [m.logs,List.filter_append,none,List.append_nil]
  by_cases live : e.running = true
  case neg => rw [stopped run (by simpa using live)]; exact ⟨k,[],by simp,rule.none⟩
  cases unroll run live with
  | error _ eq => rw [eq]; exact ⟨k,[],by simp [exceptionalHalt],rule.none⟩
  | resumeError _ _ _ eq => rw [eq]; exact ⟨k,[],by simp [exceptionalHalt],rule.none⟩
  | @next f hs tail =>
    have lower : measure f < measure e := step_decreases _ live hs
    rcases step_cases hs with ⟨_,_,eq,m,_⟩ | ⟨_,_,_,eq,_⟩ <;> cases eq
    obtain ⟨kz,l,logs,hl⟩ := run_fixes rule tail (m.msg ▸ ne)
      (fun sent => children (.next live hs sent)) (m.state.occupied o)
      (rule.same (m.state.other o (Ne.symm ne)) k)
    exact ⟨kz,l,by rw [logs,quiet m],hl⟩
  | @child c msg r child f hs body back tail =>
    have lower : measure f < measure e := (step_decreases _ live hs).2 child f body.gas back
    rcases step_cases hs with ⟨_,_,eq,_⟩ | ⟨_,_,_,eq,m⟩ <;> cases eq
    have aim : Aimed b c msg ∨ msg.currentTarget ≠ b := by
      by_cases eq : msg.currentTarget = b
      case neg => exact .inr eq
      cases ht : msg.target with
      | none => exact absurd (eq ▸ o) (m.fresh ht).2
      | some =>
        obtain ⟨kind,ops,l⟩ := m.target (by rw [ht]; rfl)
        refine .inl ⟨eq,kind,e,r,ops,l,?_⟩
        have cur := l.current
        rw [eq] at cur
        cases kind <;> first | exact .inl rfl | exact .inr rfl | exact absurd cur.symm ne
    have keep := m.spares o
    obtain ⟨kc,lc⟩ := children (.here live hs) body aim keep i
      (rule.same (m.moves.state.other o (Ne.symm ne)) k)
    obtain ⟨st,hm,_,hl,_⟩ := m.returns back
    obtain ⟨kz,l,logs,ll⟩ := run_fixes rule tail (by rw [hm,m.moves.msg]; exact ne)
      (fun sent => children (.later live hs body back sent))
      (st ▸ child_occupied body keep) (st ▸ kc)
    have base := quiet m.moves
    by_cases ok : child.error = .none
    · refine ⟨kz,own b child.substate ++ l,?_,rule.both (lc ok) ll⟩
      rw [logs,← base]
      unfold own
      rw [hl,ok]
      simp
    · refine ⟨kz,l,?_,ll⟩
      have bad : child.error.isNone = false := by
        cases h : child.error <;> first | exact absurd h ok | rfl
      rw [logs,← base]
      unfold own
      rw [hl,bad]
      rfl
termination_by measure e

theorem fresh_logs [Apart fork b] {msg : Message fork} {t p : TransactionState} {u v : Substate}
    (h : Opens msg t u.child p v) : own b v = [] := by
  obtain ⟨l,logs,sys⟩ := h.logs
  unfold own
  rw [logs]
  refine List.filter_eq_nil_iff.mpr fun x hx => ?_
  have ne : b ≠ SYSTEM_ADDRESS := Apart.apart (sys x hx).1
  simpa [(sys x hx).2] using ne.symm

/-- A message to another account keeps `K` if the messages it sends do. -/
theorem message_fixes [Apart fork b] (rule : Rule b K L) {c child : Evm fork Meter} {msg : Message fork}
    (run : ChildRun c msg child) (ne : msg.currentTarget ≠ b)
    (children : ∀ {s c' msg' child'}, Enters c msg s → Sent s c' msg' → ChildRun c' msg' child' →
      (Aimed b c' msg' ∨ msg'.currentTarget ≠ b) → Fixes b K L c' msg' child') :
    Fixes b K L c msg child := by
  intro keep i k
  have go {q p v} {z : Evm fork Meter} (o : Occupied b q) (k : K i q) (opens : Opens msg q c.substate.child p v)
      (serves : Serves msg p v z)
      (enters : precompileAddress fork msg = none → Enters c msg (start msg p v msg.gas)) :
      Occupied b z.state ∧ K i z.state ∧ L (own b z.substate) := by
    obtain ⟨o,un⟩ := opens.all.2 o
    have k := rule.same un k
    rcases serves with ⟨ord,ex⟩ | ⟨_,st,logs,_⟩
    · have run : RunsFrame (start (Meter := Meter) msg p v msg.gas) z := ⟨msg.gas,start_held ..,ex⟩
      obtain ⟨kz,l,eq,hl⟩ := run_fixes rule run ne (children (enters ord)) o k
      refine ⟨(run_steady run).occupied o,kz,?_⟩
      rw [eq,show own b (start (Meter := Meter) msg p v msg.gas).substate = [] from fresh_logs opens]
      exact hl
    · refine ⟨st ▸ o,st ▸ k,?_⟩
      have : own b z.substate = own b v := by unfold own; rw [logs]
      rw [this,fresh_logs opens]
      exact rule.none
  cases child_ends run with
  | failed bad state => exact ⟨rule.same (.of_world state) k,fun ok => absurd ok bad⟩
  | call target opens serves good eq =>
    subst eq
    obtain ⟨_,k,l⟩ := go keep.1 k opens serves fun ord => .call target ord opens
    exact ⟨k,fun _ => l⟩
  | @create q p v code z target prepared opens serves good state logs fine =>
    have ne := Ne.symm ne
    obtain ⟨_,same,un⟩ := prepared_other ne prepared
    have o : Occupied b q := by unfold Occupied; rw [same]; exact keep.1
    obtain ⟨_,k,l⟩ := go o (rule.same un k) opens serves fun ord => .create target ord prepared opens
    refine ⟨rule.same (code_other ne state).2.2 k,fun _ => ?_⟩
    have : own b child.substate = own b z.substate := by unfold own; rw [logs]
    rw [this]; exact l

/-- If a message to `b` keeps `K` whenever the messages below it do, then
    every message does, at any depth and whoever sends it. -/
theorem all_fix [Apart fork b] (rule : Rule b K L) {Genuine : Evm fork Meter → Message fork → Prop}
    (self : ∀ {c msg child}, ChildRun c msg child → Aimed b c msg → Genuine c msg →
      (∀ {s c' msg' child'}, Enters c msg s → Sent s c' msg' → ChildRun c' msg' child' →
        (Aimed b c' msg' ∨ msg'.currentTarget ≠ b) → Fixes b K L c' msg' child') →
      Fixes b K L c msg child)
    {c child : Evm fork Meter} {msg : Message fork} (run : ChildRun c msg child)
    (genuine : ∀ {c' msg'}, Inner c msg c' msg' → Aimed b c' msg' → Genuine c' msg')
    (aim : Aimed b c msg ∨ msg.currentTarget ≠ b) : Fixes b K L c msg child := by
  have below {s c' msg' child'} (enters : Enters c msg s) (sent : Sent s c' msg')
      (body : ChildRun c' msg' child') (aim : Aimed b c' msg' ∨ msg'.currentTarget ≠ b) :
      Fixes b K L c' msg' child' :=
    have : msg'.gas < msg.gas := enters.gas ▸ sent.gas
    all_fix rule self body (fun inner => genuine (.deeper enters sent inner)) aim
  rcases aim with aim | ne
  · exact self run aim (genuine .self aim) below
  · exact message_fixes rule run ne below
termination_by msg.gas

end Osaka.Tx
