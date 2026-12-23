/- How a frame ends with SELFDESTRUCT under EIP-6780. It succeeds, keeps its
   writes and logs, and sends its balance. Code and storage stay until the
   transaction ends, and then go only if it also created the account. That
   deletion, and what the beneficiary holds, are not covered. -/
import Bridge.Look

namespace Osaka.Tx
open EthLib.Base EthLib.Execution.Evm EthLib.Execution.State Tarn.Tx
open Tarn hiding Address U256 Bytes32

variable {fork : Fork} {Meter : Type} [GasMeter Meter] [LawfulGasMeter Meter] [Exact Meter]
  [Late fork] [Metered fork Meter]

theorem World.same {a : Address} {s : Own} {t : TransactionState} {u : Substate}
    (w : World a s t u) : Own.Same s (seen a t) := by
  constructor <;> intro k lt
  · have := w.slot (BitVec.ofNat 256 k)
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show k < 2^256 from lt)] at this
    rw [this]; exact Nat.mod_eq_of_lt (BitVec.isLt _)
  · have := w.temp (BitVec.ofNat 256 k)
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show k < 2^256 from lt)] at this
    rw [this]; exact Nat.mod_eq_of_lt (BitVec.isLt _)

/-- What becomes of the balance. An account that names itself keeps it. One
    of the same transaction is to be deleted, and burns what it would send to
    itself, until EIP-8246 drops that in Glamsterdam. -/
def Spent (a : Address) (to old : Nat) (z : Evm fork Meter) (left : Nat) : Prop :=
  let kept := if to = a.toU256.toNat then old else 0
  if a ∈ z.state.createdAccounts then
    left = (if fork < .glamsterdam then 0 else kept) ∧ a ∈ z.substate.accountsToDelete
  else left = kept

/-- The frame `z` of `a` ended by SELFDESTRUCT to `to`, with `s` before it. -/
def Destroyed (a : Address) (to : Nat) (s : Own) (z : Evm fork Meter) : Prop :=
  SameOutcome (.returns []) z ∧ ∃ left,
    World a {s with store := {s.store with balance := left}} z.state z.substate ∧
      Spent a to s.store.balance z left

/-- Nothing is left, or the account named itself and keeps what it had. -/
theorem Spent.either {a : Address} {to old left : Nat} {z : Evm fork Meter} (h : Spent a to old z left) :
    left = 0 ∨ (to = a.toU256.toNat ∧ left = old) := by
  have own (h : left = if to = a.toU256.toNat then old else 0) :
      left = 0 ∨ (to = a.toU256.toNat ∧ left = old) := by
    split at h
    · rename_i eq; exact .inr ⟨eq,h⟩
    · exact .inl h
  unfold Spent at h
  dsimp only at h
  split at h
  · obtain ⟨h,_⟩ := h
    split at h
    · exact .inl h
    · exact own h
  · exact own h

theorem Destroyed.same {a : Address} {to : Nat} {s : Own} {z : Evm fork Meter} (h : Destroyed a to s z) :
    Own.Same s (seen a z.state) := by
  obtain ⟨_,_,w,_⟩ := h
  have same := w.same
  exact ⟨same.slot,same.temp⟩

theorem Destroyed.logs {a : Address} {to : Nat} {s : Own} {z : Evm fork Meter} (h : Destroyed a to s z) :
    s.logs.map (emitted a) = (own a z.substate).map observed := by
  obtain ⟨_,_,w,_⟩ := h
  exact w.logs

private theorem same_created {t p : TransactionState} {a : Address} {f : Account → Except StateError Account}
    (h : t.modifyState fork a f = .ok p) : p.createdAccounts = t.createdAccounts := by
  obtain ⟨y,_,h⟩ := bind_ok_iff.mp h
  dsimp only at h
  split at h <;> cases h <;> rfl

/-- The whole balance of `a` moves to `b`. -/
private theorem sent_all {t p : TransactionState} {a b : Address} (o : Occupied a t)
    (h : t.moveEther fork a b (t.getAccount a).balance = .ok p) :
    (p.getAccount a).balance = if b = a then (t.getAccount a).balance else 0 := by
  split
  · rename_i eq; subst eq
    rw [(returned o h).account]
  rename_i ne
  obtain ⟨m,h1,h2⟩ := bind_ok_iff.mp h
  have mid := changed (y := {t.getAccount a with balance := (t.getAccount a).balance - (t.getAccount a).balance})
    (ite_eq_right (Nat.lt_irrefl _)) o h1
  rw [(modified_other (Ne.symm ne) h2).2.1,mid]
  exact BitVec.sub_self _

variable {cd : TxCall} {s : Own} {e f : Evm fork Meter}

theorem destroy_stops (ext : Fetches e .selfdestruct)
    (hs : EthLib.Execution.Evm.step fork e = .ok (.next f)) : f.running = false := by
  have hr := ran (destroy_dispatch ext) hs
  unfold selfdestructStep at hr
  by_cases early : fork ≥ .glamsterdam ∧ e.message.isStatic = true
  · simp only [early,and_self,↓reduceIte] at hr; cases hr
  simp only [early,↓reduceIte] at hr
  obtain ⟨⟨_,_⟩,-,hr⟩ := bind_ok_iff.mp hr
  obtain ⟨_,-,hr⟩ := bind_ok_iff.mp hr
  rcases keepReads_eq_ok hr with hr | ⟨_,rfl⟩
  case inr => rfl
  obtain ⟨_,-,hr⟩ := bind_ok_iff.mp hr
  obtain ⟨_,-,hr⟩ := bind_ok_iff.mp hr
  unfold finishSelfdestruct at hr
  split at hr
  · cases hr
  obtain ⟨_,-,hr⟩ := bind_ok_iff.mp hr
  cases hr
  rfl

theorem destroy_ends [Apart fork e.message.currentTarget] (h : Rel cd (state e s) e)
    (alive : Occupied e.message.currentTarget e.state)
    (fresh : e.output = .empty)
    (ext : Fetches e .selfdestruct)
    (hs : EthLib.Execution.Evm.step fork e = .ok (.next f)) (good : f.error = none) :
    ∃ to, EVM.step cd (bytes e.code) (state e s) = .exit (.done (.destroys to s)) ∧
      Destroyed e.message.currentTarget to s f ∧ f.message = e.message := by
  have hr := ran (destroy_dispatch ext) hs
  unfold selfdestructStep at hr
  by_cases early : fork ≥ .glamsterdam ∧ e.message.isStatic = true
  · simp only [early,and_self,↓reduceIte] at hr; cases hr
  simp only [early,↓reduceIte] at hr
  obtain ⟨⟨x,e1⟩,h1,hr⟩ := bind_ok_iff.mp hr
  obtain ⟨_,-,hr⟩ := bind_ok_iff.mp hr
  have start := ((popped h1).trans (accessed (x := toAddressMasked x))).trans (touched (x := toAddressMasked x))
  have on : (recordAccountRead (accessAddress e1 (toAddressMasked x)).2 (toAddressMasked x)).running = true := by
    have r := h.base.running
    obtain ⟨_,-,h1⟩ := bind_ok_iff.mp h1
    cases h1
    unfold accessAddress
    split <;> exact r
  generalize recordAccountRead (accessAddress e1 (toAddressMasked x)).2 (toAddressMasked x) = e2 at hr start on
  rcases keepReads_eq_ok hr with hr | ⟨_,rfl⟩
  case inr => cases good
  obtain ⟨e3,h2,hr⟩ := bind_ok_iff.mp hr
  obtain ⟨e4,h3,hr⟩ := bind_ok_iff.mp hr
  have all := (start.trans (charged h2)).trans (state_charged h3)
  have on : e4.running = true := by
    obtain ⟨_,-,h2⟩ := bind_ok_iff.mp h2
    obtain ⟨_,-,h3⟩ := bind_ok_iff.mp h3
    cases h2; cases h3; exact on
  unfold finishSelfdestruct at hr
  split at hr
  · cases hr
  rename_i free
  obtain ⟨p,hp,hr⟩ := bind_ok_iff.mp hr
  have hp := mapped hp
  cases hr
  have out : e4.output = .empty := (all.mute on).2.trans fresh
  have msg := all.msg
  have w := World.still h.world (.of_world all.state) all.logs
  have o := alive.of_world all.state
  rw [← msg] at w o ⊢
  have quiet : cd.static = false := by
    rw [h.env.static,← msg]; simpa using free
  refine ⟨x.toNat % 2^160,?_,⟨⟨rfl,good,by rw [show bytes _ = bytes e4.output from rfl,out]; rfl,
    fun _ _ => ?_⟩,?_⟩,rfl⟩
  · clear hs hp w o all on out msg good
    rw [steps ext]
    rcases e with ⟨p,⟨_|⟨y,st⟩,_⟩,_⟩ <;> cases h1
    simp only [EVM.execute,state,EVM.frame,view,List.map_cons,quiet,Bool.false_eq_true,ite_false]
  · rw [show words _ = words e4.output from rfl,out]; rfl
  unfold selfdestructTransfer at hp
  simp only [show fork ≥ .dencun from Late.dencun,ite_true] at hp
  obtain ⟨m,hm,hp⟩ := bind_ok_iff.mp hp
  have one := sent_all o hm
  have kept := (moved_shift hm).2 o
  have none : (own e4.message.currentTarget {e4.substate with
      logs := pushTransferLog fork e4.substate.logs e4.message.currentTarget (toAddressMasked x)
        (e4.state.getAccount e4.message.currentTarget).balance}) = own e4.message.currentTarget e4.substate := by
    obtain ⟨l,logs,sys⟩ := transfer_logs (fork := fork) (a := e4.message.currentTarget)
      (b := toAddressMasked x) e4.substate.logs (e4.state.getAccount e4.message.currentTarget).balance
    unfold own
    rw [logs,List.filter_append]
    refine (congrArg _ (List.filter_eq_nil_iff.mpr fun y hy => ?_)).trans (List.append_nil _)
    have ne : e4.message.currentTarget ≠ SYSTEM_ADDRESS := msg ▸ Apart.apart (sys y hy).1
    simpa [(sys y hy).2] using ne.symm
  split at hp
  · rename_i made
    have two := (balance_shift hp).2 kept.1
    have zero : (p.getAccount e4.message.currentTarget).balance = 0 :=
      congrArg (·.balance) (changed (f := fun y => .ok {y with balance := 0}) rfl kept.1 hp)
    have made' : e4.message.currentTarget ∈ p.createdAccounts := by rw [same_created hp]; exact made.2
    refine ⟨0,⟨fun k => (w.slot k).trans (by rw [two.2.slot,kept.2.slot]),
      fun k => (w.temp k).trans (by rw [two.2.temp,kept.2.temp]),by rw [zero]; rfl,?_⟩,?_⟩
    · exact w.logs.trans (congrArg (List.map observed) none.symm)
    · unfold Spent
      dsimp only
      rw [ite_eq_left made',ite_eq_left made.1]
      refine ⟨rfl,?_⟩
      simp [made']
  · rename_i old
    cases hp
    refine ⟨(p.getAccount e4.message.currentTarget).balance.toNat,⟨fun k => (w.slot k).trans (by rw [kept.2.slot]),
      fun k => (w.temp k).trans (by rw [kept.2.temp]),rfl,?_⟩,?_⟩
    · exact w.logs.trans (congrArg (List.map observed) none.symm)
    · have kept : (p.getAccount e4.message.currentTarget).balance.toNat =
          if x.toNat % 2^160 = e4.message.currentTarget.toU256.toNat then s.store.balance else 0 := by
        rw [one]
        by_cases eq : toAddressMasked x = e4.message.currentTarget
        · rw [ite_eq_left eq,ite_eq_left (by rw [← masked_word,eq]),show s.store.balance = _ from w.balance]
        · rw [ite_eq_right eq,ite_eq_right (fun h => eq (masked_self h))]; rfl
      unfold Spent
      dsimp only
      split
      · rename_i made
        rw [ite_eq_right (fun early => old ⟨early,made⟩)]
        exact ⟨kept,by simp [made]⟩
      · exact kept

end Osaka.Tx
