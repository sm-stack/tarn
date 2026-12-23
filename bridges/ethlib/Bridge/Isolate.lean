/- What a callee can do to an account that it does not run as. A frame
   writes only its own account, so storage and logs of `b` change only in
   frames of `b`. A static frame changes nothing for an occupied account. -/
import Bridge.Callee

namespace Osaka.Tx
open EthLib.Base EthLib.Execution.Evm EthLib.Execution.State
open Tarn hiding Address U256 Bytes32

variable {fork : Fork} {Meter : Type} [GasMeter Meter] [LawfulGasMeter Meter] [Exact Meter]
  [Late fork] [Metered fork Meter]

/-- What every run keeps: the state before the transaction, and that an
    account has a nonce or code. -/
structure Steady (t p : TransactionState) : Prop where
  parent : p.parent = t.parent
  occupied : ∀ {b}, Occupied b t → Occupied b p

theorem Steady.trans {t p q : TransactionState} (h : Steady t p) (k : Steady p q) : Steady t q :=
  ⟨k.parent.trans h.parent,k.occupied ∘ h.occupied⟩
theorem Shift.steady {a : Address} {t p : TransactionState} (h : Shift a t p) : Steady t p :=
  ⟨h.parent,h.occupied⟩

/-- What a message keeps of an account that it does not create. -/
def Spares (b : Address) (msg : Message fork) (t : TransactionState) : Prop :=
  Occupied b t ∧ (msg.target = none → msg.currentTarget ≠ b)

theorem Sends.spares {e c : Evm fork Meter} {msg : Message fork} {k : Resume fork Meter} {b : Address}
    (h : Sends e c msg k)
    (o : Occupied b e.state) : Spares b msg c.state :=
  ⟨h.moves.state.occupied o,fun none eq => (h.fresh none).2 (eq ▸ o)⟩

theorem Opens.all {msg : Message fork} {t p : TransactionState} {u v : Substate} (h : Opens msg t u p v) :
    p.parent = t.parent ∧ ∀ {c}, Occupied c t → Occupied c p ∧ Unmoved c t p := by
  cases h with
  | moved _ h => exact moved_shift h
  | kept _ eq => rw [eq]; exact ⟨rfl,fun o => ⟨o,.refl⟩⟩

private theorem modified_parent {t p : TransactionState} {a : Address} {f : Account → Except StateError Account}
    (h : t.modifyState fork a f = .ok p) : p.parent = t.parent := by
  obtain ⟨y,_,h⟩ := bind_ok_iff.mp h
  dsimp only at h
  split at h <;> cases h <;> rfl

private theorem prepared_parent {t p : TransactionState} {a : Address}
    (h : prepareCreation fork t a = .ok p) : p.parent = t.parent := by
  unfold prepareCreation at h
  simp only [show fork ≥ .spuriousDragon from Late.spuriousDragon,ite_true] at h
  have h := mapped h
  exact modified_parent (t := (t.destroyStorage a).markAccountCreated a) h

private theorem code_parent {t p : TransactionState} {a : Address} {code : ByteArray}
    (h : t.setCode fork a code = .ok p) : p.parent = t.parent := by
  unfold TransactionState.setCode at h
  dsimp only at h
  split at h <;> have eq := modified_parent h <;> exact eq

/-- How a message ends. A failure keeps nothing. -/
inductive Ends (c : Evm fork Meter) (msg : Message fork) (child : Evm fork Meter) : Prop where
  | failed (bad : child.error ≠ none) (state : world child.state = world c.state)
  | call {p v} {z : Evm fork Meter} (target : msg.target.isSome = true)
      (opens : Opens msg c.state c.substate.child p v)
      (serves : Serves msg p v z) (good : z.error = none) (eq : child = z)
  | create {q p v code} {z : Evm fork Meter} (target : msg.target = none)
      (prepared : prepareCreation fork c.state msg.currentTarget = .ok q)
      (opens : Opens msg q c.substate.child p v) (serves : Serves msg p v z) (good : z.error = none)
      (state : z.state.setCode fork msg.currentTarget code = .ok child.state)
      (logs : child.substate.logs = z.substate.logs) (fine : child.error = none)

private theorem deposited {t : TransactionState} {z child : Evm fork Meter}
    (h : depositCode fork t z = .ok child) :
    (child.error ≠ none ∧ child.state = z.state.restoreTxState t) ∨
    (z.error = none ∧ child.error = none ∧ child.substate.logs = z.substate.logs ∧
      ∃ code, z.state.setCode fork z.message.currentTarget code = .ok child.state) := by
  unfold depositCode at h
  dsimp only at h
  split at h
  · rename_i bad
    cases h
    exact .inl ⟨fun eq => by simp only at eq; simp [eq] at bad,rfl⟩
  rename_i good
  have good : z.error = none := by simpa using good
  split at h
  · cases h; exact .inl ⟨by simp,rfl⟩
  split at h
  · cases h; exact .inl ⟨by simp,rfl⟩
  split at h
  · simp only [show fork ≥ .homestead from Late.homestead,ite_true] at h
    cases h; exact .inl ⟨by simp,rfl⟩
  split at h
  · cases h; exact .inl ⟨by simp,rfl⟩
  obtain ⟨p,hp,h⟩ := bind_ok_iff.mp h
  cases h
  exact .inr ⟨good,good,rfl,_,mapped hp⟩

private theorem rolled {t : TransactionState} {z : Evm fork Meter} :
    (z.error = none ∧ rollbackOnError t z = z) ∨
    (z.error ≠ none ∧ (rollbackOnError t z).error = z.error ∧
      (rollbackOnError t z).state = z.state.restoreTxState t) := by
  cases h : z.error with
  | none => exact .inl ⟨rfl,by simp [rollbackOnError,h]⟩
  | some => exact .inr ⟨by simp,by simp [rollbackOnError,h],by simp [rollbackOnError,h]⟩

private theorem Parts.ends {c child : Evm fork Meter} {msg : Message fork} (h : Parts c msg child)
    (par : ∀ {p v} {z : Evm fork Meter}, Executes msg p v msg.gas z →
      z.state.parent = p.parent ∧ z.message = msg) : Ends c msg child := by
  have served {p v} {z : Evm fork Meter} (h : Serves msg p v z) : z.state.parent = p.parent ∧ z.message = msg := by
    rcases h with ⟨_,ex⟩ | ⟨m,eq,_⟩
    · exact par ex
    · exact ⟨congrArg _ eq,m⟩
  cases h with
  | @call p v z target opens serves ends =>
    subst ends
    rcases rolled (t := c.state) (z := z) with ⟨good,eq⟩ | ⟨bad,err,state⟩
    · exact .call target opens serves good eq
    · refine .failed (err ▸ bad) ?_
      rw [state]
      exact restored ((served serves).1.trans opens.all.1)
  | @create q p v z target prepared opens serves ends =>
    rcases rolled (t := q) (z := z) with ⟨good,eq⟩ | ⟨bad,err,state⟩
    · rw [eq] at ends
      rcases deposited ends with ⟨bad,st⟩ | ⟨_,fine,logs,code,st⟩
      · refine .failed bad ?_
        rw [st]
        refine restored (((served serves).1.trans opens.all.1).trans ?_)
        exact prepared_parent prepared
      · exact .create target prepared opens serves good ((served serves).2 ▸ st) logs fine
    · rcases deposited ends with ⟨bad,st⟩ | ⟨good,_⟩
      · refine .failed bad ?_
        rw [st,state]
        simp only [world,TransactionState.restoreTxState,Prod.mk.injEq,and_true]
        refine ((served serves).1.trans opens.all.1).trans ?_
        exact prepared_parent prepared
      · rw [err] at good; exact absurd good bad

private def Whole (e z : Evm fork Meter) : Prop := z.message = e.message ∧ Steady e.state z.state
private def Part (c : Evm fork Meter) (msg : Message fork) (child : Evm fork Meter) : Prop :=
  child.state.parent = c.state.parent ∧ Ends c msg child ∧
    ∀ {b}, Spares b msg c.state → Occupied b child.state

private theorem spent {c child : Evm fork Meter} {msg : Message fork} (run : ChildRun c msg child)
    (all : ∀ {p v} {z : Evm fork Meter}, Executes msg p v msg.gas z → Whole (start msg p v msg.gas) z) :
    Part c msg child := by
  have ends := (ChildRun.parts run).ends fun ex => ⟨(all ex).2.parent,(all ex).1⟩
  have served {p v} {z : Evm fork Meter} (h : Serves msg p v z) : Steady p z.state := by
    rcases h with ⟨_,ex⟩ | ⟨_,eq,_⟩
    · exact (all ex).2
    · rw [eq]; exact ⟨rfl,id⟩
  refine ⟨?_,ends,fun {b} keep => ?_⟩
  · cases ends with
    | failed _ state => exact congrArg Prod.fst state
    | call _ opens serves _ eq => rw [eq]; exact (served serves).parent.trans opens.all.1
    | @create q p v code z target prepared opens serves good state logs fine =>
      exact (code_parent state).trans ((served serves).parent.trans (opens.all.1.trans (prepared_parent prepared)))
  · cases ends with
    | failed _ state => exact .of_world state keep.1
    | call _ opens serves _ eq => rw [eq]; exact (served serves).occupied (opens.all.2 keep.1).1
    | @create q p v code z target prepared opens serves good state logs fine =>
      have ne := Ne.symm (keep.2 target)
      have first := (prepared_other ne prepared).2.1
      have o : Occupied b q := by unfold Occupied; rw [first]; exact keep.1
      have o := (served serves).occupied (opens.all.2 o).1
      unfold Occupied
      rw [(code_other ne state).2.1]
      exact o

private theorem both {e z : Evm fork Meter} (run : RunsFrame e z) : Whole e z :=
  run_induct (P := Whole) (Q := Part) ⟨rfl,⟨rfl,id⟩⟩ ⟨rfl,⟨rfl,id⟩⟩
    (fun hs tail => by
      rcases step_cases hs with ⟨_,_,eq,m,_⟩ | ⟨_,_,_,eq,_⟩ <;> cases eq
      exact ⟨tail.1.trans m.msg,m.state.steady.trans tail.2⟩)
    (fun hs body back tail => by
      rcases step_cases hs with ⟨_,_,eq,_⟩ | ⟨_,_,_,eq,m⟩ <;> cases eq
      obtain ⟨st,hm,_⟩ := m.returns back
      refine ⟨tail.1.trans (hm.trans m.moves.msg),
        Steady.trans ⟨?_,fun o => ?_⟩ tail.2⟩
      · rw [st]; exact body.1.trans m.moves.state.parent
      · rw [st]; exact body.2.2 (m.spares o))
    spent run

/-- A run keeps its message. -/
theorem run_message {e z : Evm fork Meter} (run : RunsFrame e z) : z.message = e.message := (both run).1
theorem run_steady {e z : Evm fork Meter} (run : RunsFrame e z) : Steady e.state z.state := (both run).2

private theorem part {c child : Evm fork Meter} {msg : Message fork}
    (run : ChildRun c msg child) : Part c msg child :=
  spent run fun ex => both ⟨msg.gas,start_held ..,ex⟩

theorem child_ends {c child : Evm fork Meter} {msg : Message fork} (run : ChildRun c msg child) : Ends c msg child :=
  (part run).2.1
theorem child_occupied {b : Address} {c child : Evm fork Meter} {msg : Message fork} (run : ChildRun c msg child)
    (keep : Spares b msg c.state) : Occupied b child.state := (part run).2.2 keep

/-- No value reaches another account. -/
def Idle (msg : Message fork) : Prop :=
  (msg.shouldTransferValue = true ∧ msg.value ≠ 0) → msg.caller = msg.currentTarget

/-- `b` reads the same, its balance included. -/
structure Still (b : Address) (t p : TransactionState) : Prop extends Unmoved b t p where
  account : p.getAccount b = t.getAccount b

theorem Still.trans {b : Address} {t p q : TransactionState} (h : Still b t p) (k : Still b p q) :
    Still b t q := ⟨h.toUnmoved.trans k.toUnmoved,k.account.trans h.account⟩
theorem Still.of_world {b : Address} {t p : TransactionState} (h : world p = world t) : Still b t p :=
  ⟨.of_world h,same_account h b⟩
theorem Still.occupied {b : Address} {t p : TransactionState} (h : Still b t p) (o : Occupied b t) :
    Occupied b p := by unfold Occupied; rw [h.account]; exact o

theorem changed {t p : TransactionState} {a : Address} {y : Account}
    {f : Account → Except StateError Account} (hy : f (t.getAccount a) = .ok y)
    (alive : y.nonce ≠ 0 ∨ y.codeHash ≠ EMPTY_CODE_HASH)
    (h : t.modifyState fork a f = .ok p) : p.getAccount a = y := by
  obtain ⟨x,hx,h⟩ := bind_ok_iff.mp h
  change f (t.getAccount a) = .ok x at hx
  rw [hy] at hx; cases hx
  dsimp only at h
  split at h <;> cases h
  · rename_i empty
    simp only [show fork ≥ .paris from Late.paris,decide_true,Bool.true_and,
      TransactionState.accountExistsAndIsEmpty,TransactionState.getAccountOptional,
      TransactionState.setAccount,Std.ExtTreeMap.getElem?_insert_self,Bool.and_eq_true,
      decide_eq_true_eq] at empty
    rcases alive with bad | bad
    · exact absurd empty.1.1 bad
    · exact absurd empty.1.2 bad
  · simp [TransactionState.getAccount,TransactionState.getAccountOptional,TransactionState.setAccount]

/-- A transfer from an account to itself. -/
theorem returned {t p : TransactionState} {a b : Address} {n : U256} (o : Occupied b t)
    (h : t.moveEther fork a a n = .ok p) : Still b t p := by
  refine ⟨((moved_shift h).2 o).2,?_⟩
  obtain ⟨m,h1,h2⟩ := bind_ok_iff.mp h
  by_cases ne : b = a
  case neg => exact (modified_other ne h2).2.1.trans (modified_other ne h1).2.1
  subst ne
  unfold Account.debit at h1
  obtain ⟨x,hx,-⟩ := bind_ok_iff.mp h1
  change (if _ then _ else _) = _ at hx
  split at hx
  · cases hx
  rename_i enough
  have mid := changed (y := {t.getAccount b with balance := (t.getAccount b).balance - n})
    (ite_eq_right enough) o h1
  refine changed ?_ o h2
  rw [mid]
  have back : (t.getAccount b).balance - n + n = (t.getAccount b).balance := BitVec.sub_add_cancel ..
  have low : ¬ (t.getAccount b).balance.toNat < n.toNat := enough
  have fit : ((t.getAccount b).balance - n).toNat + n.toNat < 2^256 := by
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (Nat.le_of_not_lt low))]
    have := (t.getAccount b).balance.isLt
    omega
  exact (ite_eq_left fit).trans (by rw [back])

private def Fixed (e z : Evm fork Meter) : Prop := e.message.isStatic = true →
  z.substate.logs = e.substate.logs ∧ ∀ {b}, Occupied b e.state → Still b e.state z.state
private def Quieted (c : Evm fork Meter) (msg : Message fork) (child : Evm fork Meter) : Prop :=
  msg.isStatic = true → msg.target.isSome = true → Idle msg →
    (child.error = none → child.substate.logs = #[]) ∧ ∀ {b}, Occupied b c.state → Still b c.state child.state

private theorem Launch.idle {kind : CallKind} {e c : Evm fork Meter} {msg : Message fork}
    {k : Resume fork Meter} {o : Operands}
    (l : Launch kind e c msg k o) (s : kind = .staticcall ∨ e.message.isStatic = true) :
    msg.isStatic = true ∧ Idle msg := by
  refine ⟨?_,fun move => ?_⟩
  · rw [l.static]; rcases s with rfl | s
    · rfl
    · simp [s]
  · have v := l.value
    have t := l.transfers
    have c := l.current
    have snd := l.sender
    cases kind with
    | call =>
      have := l.dynamic rfl (s.resolve_left (by decide))
      rw [this] at v; exact absurd v move.2
    | callcode => rw [snd,c]; rfl
    | delegatecall => rw [t] at move; cases move.1
    | staticcall => exact absurd v move.2

theorem Opens.still {msg : Message fork} {t p : TransactionState} {u v : Substate} {b : Address}
    (h : Opens msg t u p v) (idle : Idle msg) (o : Occupied b t) : Still b t p := by
  cases h with
  | moved move h => rw [idle move] at h; exact returned o h
  | kept _ eq => rw [eq]; exact .of_world rfl

private theorem Opens.mute {msg : Message fork} {t p : TransactionState} {u v : Substate}
    (h : Opens msg t u p v) (idle : Idle msg) : v.logs = u.logs := by
  cases h with
  | moved move _ eq => rw [eq]; simp [pushTransferLog,idle move]
  | kept _ _ eq => rw [eq]

private theorem quieted {c child : Evm fork Meter} {msg : Message fork} (run : ChildRun c msg child)
    (all : ∀ {p v} {z : Evm fork Meter}, Executes msg p v msg.gas z → Fixed (start msg p v msg.gas) z) :
    Quieted c msg child := by
  intro s target idle
  cases child_ends run with
  | failed bad state => exact ⟨fun ok => absurd ok bad,fun _ => .of_world state⟩
  | create none => rw [none] at target; cases target
  | call _ opens serves _ eq =>
    subst eq
    rcases serves with ⟨_,ex⟩ | ⟨_,st,logs,_⟩
    · obtain ⟨logs,still⟩ := all ex s
      refine ⟨fun _ => logs.trans (opens.mute idle),fun o => ?_⟩
      have first := opens.still idle o
      exact first.trans (still (first.occupied o))
    · exact ⟨fun _ => logs.trans (opens.mute idle),fun o => st ▸ opens.still idle o⟩

private theorem steady_static {e z : Evm fork Meter} (run : RunsFrame e z) : Fixed e z :=
  run_induct (P := Fixed) (Q := Quieted) (fun _ => ⟨rfl,fun _ => .of_world rfl⟩)
    (fun _ => ⟨rfl,fun _ => .of_world rfl⟩)
    (fun hs tail s => by
      rcases step_cases hs with ⟨_,_,eq,_,held⟩ | ⟨_,_,_,eq,_⟩ <;> cases eq
      have held := held s
      obtain ⟨logs,still⟩ := tail (held.msg ▸ s)
      have first {b} : Still b _ _ := .of_world (b := b) held.state
      exact ⟨logs.trans held.logs,fun o => first.trans (still (first.occupied o))⟩)
    (fun hs body back tail s => by
      rcases step_cases hs with ⟨_,_,eq,_⟩ | ⟨_,_,_,eq,m⟩ <;> cases eq
      rename_i c msg _ _ _ _
      cases ht : msg.target with
      | none => rw [(m.fresh ht).1] at s; cases s
      | some a =>
        have some_ : msg.target.isSome = true := by rw [ht]; rfl
        obtain ⟨kind,o,l⟩ := m.target some_
        obtain ⟨st,hm,_,hl,_⟩ := m.returns back
        obtain ⟨si,idle⟩ := l.idle (.inr s)
        obtain ⟨no,same⟩ := body si some_ idle
        obtain ⟨logs,still⟩ := tail (by rw [hm,m.moves.msg]; exact s)
        have first {b} (o : Occupied b _) : Still b _ _ :=
          (Still.of_world (b := b) l.held.state).trans
            (st ▸ same ((Still.of_world l.held.state).occupied o))
        refine ⟨logs.trans (hl.trans ?_),fun o => (first o).trans (still ((first o).occupied o))⟩
        split
        · rename_i ok
          rw [no (by simpa using ok),l.held.logs]; simp
        · exact l.held.logs)
    quieted run

/-- A static frame changes nothing for an occupied account, whatever it
    calls, and it logs nothing. -/
theorem run_static {e z : Evm fork Meter} {b : Address} (run : RunsFrame e z)
    (s : e.message.isStatic = true) (o : Occupied b e.state) :
    Still b e.state z.state ∧ z.substate.logs = e.substate.logs :=
  ⟨(steady_static run s).2 o,(steady_static run s).1⟩

/-- The same for a call from a static frame, and for a STATICCALL. -/
theorem call_static {kind : CallKind} {e c child : Evm fork Meter} {msg : Message fork} {k : Resume fork Meter}
    {o : Operands}
    {b : Address} (l : Launch kind e c msg k o) (run : ChildRun c msg child)
    (s : kind = .staticcall ∨ e.message.isStatic = true) (alive : Occupied b e.state) :
    Still b e.state child.state ∧ (child.error = none → child.substate.logs = #[]) := by
  obtain ⟨si,idle⟩ := l.idle s
  obtain ⟨logs,still⟩ := quieted run (fun ex => steady_static ⟨msg.gas,start_held ..,ex⟩) si
    (by rw [l.target]; rfl) idle
  have first : Still b e.state c.state := .of_world l.held.state
  exact ⟨first.trans (still (first.occupied alive)),logs⟩

end Osaka.Tx
