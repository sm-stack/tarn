-- SPDX-License-Identifier: MIT
import Spec.Model
import Tarn.Tx.Spec.Sweep
import Tarn.Tx.PackedProof

set_option synthInstance.maxSize 4000

set_option maxRecDepth 16000

namespace SeaportSpec
open Tarn hiding dispatch
open Tarn.Tx Seaport
open Tarn.Surface hiding CallBytes


/-- While the guard is set, an answer leaves the storage as it was. -/
private def Held : Allowed := fun q s a => Guarded s → Own.Same s (s.after q a)

private theorem Guarded.same {s t : Own} (h : Own.Same s t) (g : Guarded s) : Guarded t :=
  (h.temp _ (by decide)).trans g

/-- `x` returns with `Q`, or it reverts or halts. -/
private def Goes {α : Type} (allowed : Allowed) (cd : TxCall) (s : Own) (x : Tx α) (Q : α → Own → Prop) : Prop :=
  (x cd s).ends allowed Q fun | .reverts _ | .halts => True | _ => False

section
variable {α β : Type} {allowed : Allowed} {cd : TxCall} {s : Own} {x : Tx α} {Q : α → Own → Prop} {T : β → Own → Prop}

private theorem Goes.bind {f : α → Tx β} (h : Goes allowed cd s x Q)
    (g : ∀ a t, Q a t → Goes allowed cd t (f a) T) : Goes allowed cd s (x >>= f) T := by
  unfold Goes at *
  rw [Tx.bind_apply]
  generalize x cd s = r at h
  induction r with
  | ask q s k ih => exact fun a ok => ih a (h a ok)
  | pure a t => exact g a t h
  | _ => exact h
private theorem Goes.mono {Q' : α → Own → Prop} (h : Goes allowed cd s x Q) (g : ∀ a t, Q a t → Q' a t) :
    Goes allowed cd s x Q' := by
  unfold Goes at *
  generalize x cd s = r at h
  induction r with
  | ask q s k ih => exact fun a ok => ih a (h a ok)
  | pure a t => exact g a t h
  | _ => exact h
private theorem Goes.reads (h : OnlyReads x) : Goes allowed cd s x fun _ t => t = s := by
  unfold Goes
  rcases h.ends cd s with ⟨a,_,e⟩ | ⟨e,e'⟩ | e
  · rw [e]; exact rfl
  · rw [e']; trivial
  · rw [e]; trivial
private theorem Goes.read {f : α → Tx β} [h : OnlyReads x] (g : ∀ a, Goes allowed cd s (f a) T) :
    Goes allowed cd s (x >>= f) T := (Goes.reads h).bind fun a _ e => e ▸ g a
private theorem Goes.look {f : α → Tx β} {v : α} (e : x cd s = .pure v s) (g : Goes allowed cd s (f v) T) :
    Goes allowed cd s (x >>= f) T := by
  unfold Goes at *
  rw [Tx.bind_apply, e]; exact g
private theorem Goes.req {b : Bool} {e : List Nat} {f : Unit → Tx β} (g : b = true → Goes allowed cd s (f ()) T) :
    Goes allowed cd s (Core.req b e >>= f) T := by
  unfold Core.req
  cases b
  · trivial
  · exact g rfl
private theorem Goes.done {a : α} (h : Q a s) : Goes allowed cd s (pure a) Q := h
private theorem Goes.assoc {γ : Type} {f : α → Tx β} {g : β → Tx γ} {T : γ → Own → Prop}
    (h : Goes allowed cd s (x >>= fun a => f a >>= g) T) : Goes allowed cd s ((x >>= f) >>= g) T := by
  rwa [Tx.bind_assoc]
private theorem Goes.ite {p : Prop} [Decidable p] {y : Tx α} (h : p → Goes allowed cd s x Q)
    (g : ¬ p → Goes allowed cd s y Q) : Goes allowed cd s (if p then x else y) Q := by
  split
  · exact h ‹_›
  · exact g ‹_›
private theorem Goes.fork {p : Prop} [Decidable p] {y : Tx α} {f : α → Tx β} (h : p → Goes allowed cd s (x >>= f) T)
    (g : ¬ p → Goes allowed cd s (y >>= f) T) : Goes allowed cd s ((if p then x else y) >>= f) T := by
  split
  · exact h ‹_›
  · exact g ‹_›
private theorem Goes.sstore {q v : Nat} : Goes allowed cd s (sstore q v) fun _ t => t = s.sstore q v := by
  unfold Goes Tx.sstore Tx.write
  split
  · trivial
  · exact rfl
private theorem Goes.tstore {q v : Nat} : Goes allowed cd s (tstore q v) fun _ t => t = s.tstore q v := by
  unfold Goes Tx.tstore Tx.write
  split
  · trivial
  · exact rfl
/-- What holds of the state of a loop, of the one that a turn hands on. -/
private def Turned {σ : Type} (I : σ → Own → Prop) : ForInStep σ → Own → Prop
  | .done a, t | .yield a, t => I a t
private theorem Goes.each_turn {σ : Type} {I : σ → Own → Prop} {g : Nat → σ → Tx (ForInStep σ)}
    (each : ∀ i a u, I a u → Goes allowed cd u (g i a) (Turned I)) :
    ∀ n a u, I a u → Goes allowed cd u (turns g n a) I := by
  intro n
  induction n with
  | zero => exact fun a u h => .done h
  | succ n ih =>
    intro a u h
    refine (each _ a u h).bind ?_
    rintro (b | b) v h
    · exact .done h
    · exact ih b v h
private theorem Goes.loop {σ : Type} {r : Std.Legacy.Range} {init : σ} {f : Nat → σ → Tx (ForInStep σ)}
    (I : σ → Own → Prop) (start : I init s) (each : ∀ i a u, I a u → Goes allowed cd u (f i a) (Turned I)) :
    Goes allowed cd s (forIn (m := Tx) r init f) I := by
  show Goes _ _ _ (Core.forLoop ..) _
  unfold Core.forLoop
  refine Goes.each_turn (fun i a u h => ?_) _ _ _ start
  refine Goes.bind (Q := fun | .brk b, t | .cont b, t => I b t) ((each _ _ _ h).bind ?_) ?_ <;>
    rintro (_ | _) _ h <;> exact .done h
private theorem Goes.leaves {x : Tx (List Nat)} {Q : List Nat → Own → Prop} {P : Own → Prop}
    (h : Goes allowed cd s x Q) (g : ∀ a t, Q a t → P t) : Run.wp allowed (x cd s) (Leaves P) := by
  unfold Goes at h
  generalize x cd s = r at h
  induction r with
  | ask q s k ih => exact fun a ok => ih a (h a ok)
  | pure a t => exact g a t h
  | raw | destroys => exact h.elim
  | _ => trivial
end

/-! ### Steps that leave the storage -/

/-- What a step may need for that: the guard set, and callees that `Held` allows.
    One that makes no call but static ones needs nothing. -/
private def Shut (guard : Bool) (allowed : Allowed) (s : Own) : Prop :=
  guard = true → (∀ q s a, allowed q s a → Held q s a) ∧ Guarded s

private theorem Shut.same {guard : Bool} {allowed : Allowed} {s t : Own} (h : Own.Same s t) (g : Shut guard allowed s) :
    Shut guard allowed t := fun on => ⟨(g on).1,(g on).2.same h⟩
private theorem Shut.held {s : Own} (g : Guarded s) : Shut true Held s := fun _ => ⟨fun _ _ _ h => h,g⟩

/-- `x` leaves both kinds of storage as they were. -/
private class Quiet {α : Type} (guard : Bool) (x : Tx α) : Prop where
  ends : ∀ allowed cd s, Shut guard allowed s → Goes allowed cd s x fun _ t => Own.Same s t

namespace Quiet
variable {α β : Type} {guard : Bool} {x : Tx α}

private instance (priority := low) reads [h : OnlyReads x] : Quiet guard x :=
  ⟨fun _ _ _ _ => (Goes.reads h).mono fun _ _ e => e ▸ .refl⟩
private instance bind {f : α → Tx β} [h : Quiet guard x] [k : ∀ a, Quiet guard (f a)] : Quiet guard (x >>= f) :=
  ⟨fun allowed cd s g => (h.ends allowed cd s g).bind fun a t e => ((k a).ends allowed cd t (g.same e)).mono fun _ _ e' => e.trans e'⟩
private instance branch {p : Prop} [Decidable p] {y : Tx α} [h : Quiet guard x] [k : Quiet guard y] : Quiet guard (if p then x else y) := by
  split <;> assumption
private instance done {a : α} : Quiet guard (pure a : Tx α) := reads
private instance call {a v g : Nat} {i : List Nat} : Quiet true (Tx.call a v g i) := ⟨fun allowed cd s on => by
  unfold Goes Tx.call
  split
  · trivial
  · rintro (_ | _) ok
    · exact .refl
    · exact (on rfl).1 _ _ _ ok (on rfl).2⟩
private instance static {a g : Nat} {i : List Nat} : Quiet guard (Tx.static a g i) := ⟨fun _ _ _ _ _ _ => .refl⟩
private instance gas : Quiet guard Tx.gas := ⟨fun _ _ _ _ _ _ => .refl⟩
private instance codeSize {a : Nat} : Quiet guard (Tx.codeSize a) := ⟨fun _ _ _ _ _ _ => .refl⟩
private instance log {ts bs : List Nat} : Quiet guard (Tx.logBytes ts bs) := ⟨fun _ cd s _ => by
  unfold Goes Tx.logBytes Tx.emit Tx.write
  split
  · trivial
  · exact ⟨fun _ _ => rfl,fun _ _ => rfl⟩⟩
private instance loop {σ : Type} {r : Std.Legacy.Range} {init : σ} {f : Nat → σ → Tx (ForInStep σ)}
    [turn : ∀ i a, Quiet guard (f i a)] : Quiet guard (forIn (m := Tx) r init f) := by
  suffices go : ∀ (g : Nat → σ → Tx (ForInStep σ)), (∀ i a, Quiet guard (g i a)) → ∀ n a, Quiet guard (turns g n a) by
    show Quiet guard (Core.forLoop ..)
    unfold Core.forLoop
    refine go _ (fun _ _ => bind (h := bind (k := ?_)) (k := ?_)) _ _ <;> rintro (_ | _) <;> infer_instance
  intro g each n
  induction n with
  | zero => exact fun a => inferInstanceAs (Quiet guard (pure a : Tx σ))
  | succ n ih =>
    intro a
    refine bind (h := each _ a) (k := ?_)
    rintro (b | b)
    · exact inferInstanceAs (Quiet guard (pure b : Tx σ))
    · exact ih b
end Quiet

private instance : OnlyReads (Core.callSize : Tx Nat) := by unfold Core.callSize; infer_instance
private instance : OnlyReads Tx.timestamp := inferInstanceAs (OnlyReads (View.toTx _))
private instance : OnlyReads Tx.number := inferInstanceAs (OnlyReads (View.toTx _))
private instance {n : Nat} : OnlyReads (Tx.blockhash n) := inferInstanceAs (OnlyReads (View.toTx _))
private instance {n : Nat} : OnlyReads (Tx.argument n) := ⟨fun _ _ => .inl ⟨_,trivial,rfl⟩⟩
tx_derive OnlyReads for revertWithReasonIfAny, firstWord, assertNonZeroAmount, checkConduit, less,
  assertValidBasicOrderParameters, bulkOrderRoot

private instance {guard : Bool} {a : Address} {d l v : Nat} {b : CallBytes} : Quiet guard (assertValidEIP1271Signature a d b l v) := by
  unfold assertValidEIP1271Signature; try dsimp only
  repeat' first
    | with_reducible refine Quiet.branch (h := ?_) (k := ?_)
    | with_reducible refine Quiet.bind (h := ?_) (k := fun _ => ?_)
    | infer_instance
    | dsimp only
private instance {guard : Bool} {a : Address} {h : Nat} {b : CallBytes} : Quiet guard (verifySignature a h b) := by
  unfold verifySignature; try dsimp only
  repeat' first
    | with_reducible refine Quiet.branch (h := ?_) (k := ?_)
    | with_reducible refine Quiet.bind (h := ?_) (k := fun _ => ?_)
    | infer_instance
    | dsimp only
tx_derive (Quiet true) for performERC20Transfer, performERC721Transfer, performERC1155Transfer,
  transferNativeTokens, execute

private instance {s h o r a t : Nat} {l : List Nat} : Quiet true (callZone s h o r a t l) := by
  unfold callZone; try dsimp only
  repeat' first
    | with_reducible refine Quiet.branch (h := ?_) (k := ?_)
    | with_reducible refine Quiet.bind (h := ?_) (k := fun _ => ?_)
    | infer_instance
    | dsimp only
private instance {i k : Nat} : Quiet true (transferIndividual721Or1155Item i k) := by
  unfold transferIndividual721Or1155Item; try dsimp only
  infer_instance
private instance : Quiet true transferNativeTokensAndFinalize := by
  unfold transferNativeTokensAndFinalize; try dsimp only
  infer_instance
private instance {o : Bool} {k e : Nat} {t a b : Address} {w : U256} {l : List Nat} :
    Quiet true (accumulateAndTrigger o k t a b w e l) := by
  unfold accumulateAndTrigger; try dsimp only
  repeat' first
    | with_reducible refine Quiet.branch (h := ?_) (k := ?_)
    | with_reducible refine Quiet.bind (h := ?_) (k := fun _ => ?_)
    | infer_instance
    | dsimp only
private instance {o : Bool} {k y : Nat} {n a b : Address} {i m : U256} :
    Quiet true (transferERC20AndFinalize o k y n a b i m) := by
  unfold transferERC20AndFinalize; try dsimp only
  repeat' first
    | with_reducible refine Quiet.branch (h := ?_) (k := ?_)
    | with_reducible refine Quiet.bind (h := ?_) (k := fun _ => ?_)
    | infer_instance
    | dsimp only

/-! ### The parts of a fill -/

section
variable {cd : TxCall} {s : Own}

private theorem guard_sets {allowed : Allowed} : Goes allowed cd s setReentrancyGuard fun _ t =>
    s.temp REENTRANCY_GUARD_SLOT % W = 0 ∧ t = s.tstore REENTRANCY_GUARD_SLOT 1 := by
  unfold setReentrancyGuard assertNonReentrant
  refine .assoc (.look (v := s.temp REENTRANCY_GUARD_SLOT % W) rfl (.req fun free => ?_))
  exact Goes.tstore.mono fun _ _ e => ⟨of_decide_eq_true free,e⟩

private theorem guarded_tstore : Guarded (s.tstore REENTRANCY_GUARD_SLOT 1) := rfl

/-- Nothing is left of a fill that finds the guard set. -/
private theorem guard_refuses {α : Type} {allowed : Allowed} {f : Unit → Tx α} {Q : α → Own → Prop} (g : Guarded s) :
    Goes allowed cd s (setReentrancyGuard >>= f) Q :=
  guard_sets.bind fun _ _ h => absurd (h.1.symm.trans g) (by decide)

private theorem Goes.of_quiet {α : Type} {x : Tx α} {Q : α → Own → Prop} (h : Quiet true x) (on : Guarded s)
    (g : ∀ a t, Own.Same s t → Q a t) : Goes Held cd s x Q := (h.ends Held cd s (.held on)).mono g

private theorem prepare_goes {a b c d e : Nat} : Goes Held cd s (prepareBasicFulfillment a b c d e) fun _ t =>
    s.temp REENTRANCY_GUARD_SLOT % W = 0 ∧ Own.Same (s.tstore REENTRANCY_GUARD_SLOT 1) t := by
  unfold prepareBasicFulfillment
  refine guard_sets.bind fun _ t h => ?_
  obtain ⟨free,rfl⟩ := h
  refine Goes.of_quiet ?_ guarded_tstore fun _ _ e => ⟨free,e⟩
  dsimp only
  repeat' first
    | with_reducible refine Quiet.branch (h := ?_) (k := ?_)
    | with_reducible refine Quiet.bind (h := ?_) (k := fun _ => ?_)
    | infer_instance
    | dsimp only

private theorem validate_goes {order : Bytes32} (g : Guarded s) : Goes Held cd s (validateBasicOrder order) fun h t =>
    h.base = statusAt cd order.val ∧ Open (s.slot (statusAt cd order.val) % W) ∧ Own.Same s t := by
  unfold validateBasicOrder
  refine .look (v := ⟨statusAt cd order.val⟩) rfl ?_
  refine .look (v := decide (OrderStatus.isCancelled.of (s.slot (statusAt cd order.val) % W) = 1)) rfl (.req fun live => ?_)
  refine .look (v := U256.field 16 (2^120-1) ⟨s.slot (statusAt cd order.val) % W,Nat.mod_lt _ (by decide)⟩) rfl
    (.req fun whole => ?_)
  have is_open : Open (s.slot (statusAt cd order.val) % W) :=
    ⟨by simpa using live,(field_zero ..).mp (of_decide_eq_true whole)⟩
  refine .read fun _ => ?_
  dsimp only
  split
  · refine .read fun _ => .read fun _ => .read fun _ => ?_
    exact (Goes.of_quiet (x := verifySignature _ _ _) inferInstance g fun _ _ e => e).bind fun _ _ e => .done ⟨rfl,is_open,e⟩
  · exact .done ⟨rfl,is_open,.refl⟩

/-- A step that is quiet, in the middle of a fill. -/
private theorem Goes.quiet {α β : Type} {x : Tx α} [h : Quiet true x] {f : α → Tx β} {T : β → Own → Prop} {u : Own}
    (e : Own.Same u s) (on : Guarded u) (g : ∀ a t, Own.Same u t → Goes Held cd t (f a) T) :
    Goes Held cd s (x >>= f) T := (h.ends Held cd s (.held (on.same e))).bind fun a t e' => g a t (e.trans e')

/-- What a fill leaves: `u` once the guard is set, `v` once the order has its
    status and everything is sent. -/
private def Fill (cd : TxCall) (s t : Own) : Prop := s.temp REENTRANCY_GUARD_SLOT % W = 0 ∧ ∃ order u v,
  Open (s.slot (statusAt cd order) % W) ∧ Own.Same (s.tstore REENTRANCY_GUARD_SLOT 1) u ∧
  Own.Same (u.sstore (statusAt cd order) FILLED) v ∧ t = v.tstore REENTRANCY_GUARD_SLOT 0

private theorem same_of_eq {u v : Own} (h : v = u) : Own.Same u v := h ▸ .refl
private theorem guarded_sstore {q v : Nat} (g : Guarded s) : Guarded (s.sstore q v) := g
private theorem Goes.status {α : Type} {allowed : Allowed} {status : At OrderStatus} {q : Nat} {f : Unit → Tx α} {T : α → Own → Prop}
    (at_ : status.base = q) (g : ∀ v, v = s.sstore q FILLED → Goes allowed cd v (f ()) T) :
    Goes allowed cd s (updateBasicOrderStatus status >>= f) T := by
  subst at_
  exact Goes.sstore.bind fun _ v h => g v h
private theorem Goes.clears {α : Type} {allowed : Allowed} {a : α} {Q : α → Own → Prop}
    (h : Q a (s.tstore REENTRANCY_GUARD_SLOT 0)) : Goes allowed cd s (clearReentrancyGuard >>= fun _ => pure a) Q :=
  Goes.tstore.bind fun _ _ e => e ▸ h

private theorem fill_goes : Goes Held cd s validateAndFulfillBasicOrder fun _ t => Fill cd s t := by
  unfold validateAndFulfillBasicOrder
  repeat refine Goes.read fun _ => ?_
  refine prepare_goes.bind fun order t h => ?_
  obtain ⟨free,e⟩ := h
  have on : Guarded t := guarded_tstore.same e
  refine (validate_goes on).bind fun status u h => ?_
  obtain ⟨base,before,e'⟩ := h
  rw [show _ = _ from e.slot (statusAt cd _) hashPair_lt] at before
  replace e := e.trans e'
  clear e'
  -- Every way to the write, and then every way from it to the end.
  repeat' first
    | with_reducible refine Goes.assoc ?_
    | with_reducible refine Goes.fork (fun _ => ?_) (fun _ => ?_)
    | with_reducible refine Goes.ite (fun _ => ?_) (fun _ => ?_)
    | refine Goes.quiet e guarded_tstore fun _ _ e => ?_
    | dsimp only
  all_goals
    refine Goes.status base fun _ e' => ?_
    replace e' := same_of_eq e'
    repeat' first
      | exact Goes.clears ⟨free,_,_,_,before,e,e',rfl⟩
      | with_reducible refine Goes.assoc ?_
      | with_reducible refine Goes.fork (fun _ => ?_) (fun _ => ?_)
      | with_reducible refine Goes.ite (fun _ => ?_) (fun _ => ?_)
      | refine Goes.quiet e' (guarded_sstore (guarded_tstore.same e)) fun _ _ e' => ?_
      | dsimp only

/-- The same as a change of the storage. -/
private theorem Fill.effect {t : Own} (h : Fill cd s t) : Effect cd s t ∧ Still s t := by
  obtain ⟨free,order,u,v,before,e,e',rfl⟩ := h
  refine ⟨.filled order before ?_ fun k lt ne => ?_,fun k lt => ?_⟩
  · refine (e'.slot (statusAt cd order) hashPair_lt).trans ?_
    rw [Own.slot_sstore, ite_eq_left rfl]; rfl
  · refine (e'.slot k lt).trans ?_
    rw [Own.slot_sstore, ite_eq_right ne]; exact e.slot k lt
  · by_cases at_ : k = REENTRANCY_GUARD_SLOT
    · subst at_
      rw [Own.temp_tstore, ite_eq_left rfl]; exact free.symm
    · rw [Own.temp_tstore, ite_eq_right at_]
      refine (e'.temp k lt).trans ((e.temp k lt).trans ?_)
      rw [Own.temp_tstore, ite_eq_right at_]
end

/-! ### `incrementCounter` -/

section
variable {cd : TxCall} {s : Own}

/-- The handler of the table. -/
def increments : Tx (List Nat) := incrementCounter >>= fun n => pure [n.val]

theorem increments_free (free : s.temp REENTRANCY_GUARD_SLOT % W = 0) (live : cd.static = false) :
    increments cd s = .pure [raised cd s] ((s.sstore (counterAt cd cd.sender) (raised cd s)).emit (counted cd s)) := by
  unfold increments incrementCounter assertNonReentrant
  rw [Tx.bind_assoc, Tx.bind_assoc, Ran.next (v := s.temp REENTRANCY_GUARD_SLOT % W) (t := s) rfl,
    Ran.next (Ran.passes (decide_eq_true free))]
  simp only [Tx.bind_assoc]
  have who : (Address.ofWord cd.sender).val = cd.sender := address_val (sender_lt cd)
  let old : U256 := ⟨s.slot (counterAt cd (Address.ofWord cd.sender).val) % W,Nat.mod_lt _ (by decide)⟩
  let new : U256 := Word256.ofNat (wadd (wshr 128 (cd.blockCtx.blockhash (wsub (cd.blockCtx.number % W) 1) % W)) old.val)
  have is : new.val = raised cd s := by
    show (_ % _) % _ = _
    rw [Nat.mod_mod]
    show (_ + s.slot (counterAt cd (Address.ofWord cd.sender).val) % W) % _ = _
    rw [who]; rfl
  rw [Ran.next (v := cd.blockCtx.number % W) (t := s) rfl,
    Ran.next (v := cd.blockCtx.blockhash (wsub (cd.blockCtx.number % W) 1) % W) (t := s) rfl,
    Ran.next (v := Address.ofWord cd.sender) (t := s) rfl, Ran.next (v := old) (t := s) rfl,
    Ran.next (v := Address.ofWord cd.sender) (t := s) rfl,
    Ran.next (x := S._counters.set _ new) (v := ()) (t := s.sstore (counterAt cd (Address.ofWord cd.sender).val) new.val)
      (Ran.store (q := hashPair cd (Address.ofWord cd.sender).val 0) live),
    Ran.next (v := Address.ofWord cd.sender) (t := _) rfl]
  have logs (u : Own) : CounterIncremented.emit new (Address.ofWord cd.sender) cd u =
      .pure () (u.emit ⟨[0x721c20121297512b72821b97f5326877ea8ecf4bb9948fea5bfcb6453074d37f,(Address.ofWord cd.sender).val],
        wordsBytes [new.val]⟩) := by
    show Tx.emit _ cd u = _
    unfold Tx.emit Tx.write
    rw [live]; rfl
  rw [Ran.next (x := CounterIncremented.emit new _) (logs _), who, is]
  exact congrArg (fun n => RunWith.pure [n] _) is
private theorem increments_static (static : cd.static = true) : Goes allowed cd s increments fun _ _ => False := by
  unfold increments incrementCounter assertNonReentrant
  refine .assoc (.assoc (.look (v := s.temp REENTRANCY_GUARD_SLOT % W) rfl (.req fun _ => ?_)))
  repeat' first
    | with_reducible refine Goes.assoc ?_
    | refine Goes.read fun _ => ?_
    | fail
  have stops (k : Address) (x : U256) (u : Own) : S._counters.set k x cd u = .halts := by
    show Tx.sstore (hashPair cd k.val 0) x.val cd u = _
    unfold Tx.sstore Tx.write
    rw [static]; rfl
  unfold Goes
  rw [Tx.bind_apply, stops]; trivial
theorem increments_refused (shut : s.temp REENTRANCY_GUARD_SLOT % W ≠ 0) :
    increments cd s = .reverts NoReentrantCalls := by
  unfold increments incrementCounter assertNonReentrant
  rw [Tx.bind_assoc, Tx.bind_assoc, Ran.next (v := s.temp REENTRANCY_GUARD_SLOT % W) (t := s) rfl]
  exact Ran.stopped (Ran.refuses (decide_eq_false shut))

private theorem increments_goes {allowed : Allowed} : Goes allowed cd s increments fun _ t =>
    s.temp REENTRANCY_GUARD_SLOT % W = 0 ∧ t = (s.sstore (counterAt cd cd.sender) (raised cd s)).emit (counted cd s) := by
  by_cases free : s.temp REENTRANCY_GUARD_SLOT % W = 0
  · cases live : cd.static
    · unfold Goes
      rw [increments_free free live]; exact ⟨free,rfl⟩
    · exact (increments_static live).mono fun _ _ h => h.elim
  · unfold Goes
    rw [increments_refused free]; trivial

private theorem raised_effect {l : Log} : Effect cd s ((s.sstore (counterAt cd cd.sender) (raised cd s)).emit l) := by
  refine .counter ?_ fun k _ ne => ?_
  · rw [Own.slot_emit, Own.slot_sstore, ite_eq_left rfl]
    exact Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide))
  · rw [Own.slot_emit, Own.slot_sstore, ite_eq_right ne]
end

/-! ### `cancel` and `validate` -/

private theorem field_value (w s n : Nat) (lt : s < 256) :
    fieldOf s (2^n-1) w = w / 2^s % 2^n := by
  unfold fieldOf wshr
  rw [ite_eq_left lt]
  change w / 2^s &&& (2^n-1) = _
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Kernel.Simplify.bit_mask, Nat.testBit_mod_two_pow, Bool.and_comm]

/-- The low byte of a word, and the one above it, replaced. -/
private theorem low_byte {w v : Nat} (lt : w < W) (small : v < 2^8) :
    withField 0 (W-1-(2^8-1)*2^0) w v = w - w % 2^8 + v := by
  let x := withField 0 (W-1-(2^8-1)*2^0) w v
  have fit : x < W := withField_lt (by decide)
  have value : fieldOf 0 (2^8-1) x = v := field_same 8 (by decide) small
  have high : fieldOf 8 (2^248-1) x = fieldOf 8 (2^248-1) w :=
    field_other 8 248 (by decide) small
  rw [field_value _ _ _ (by decide)] at value
  rw [field_value _ _ _ (by decide), field_value _ _ _ (by decide)] at high
  change x = _
  unfold W at lt fit
  omega
private theorem next_byte {w v : Nat} (lt : w < W) (small : v < 2^8) :
    withField 8 (W-1-(2^8-1)*2^8) w v = w - w % 2^16 + v * 2^8 + w % 2^8 := by
  let x := withField 8 (W-1-(2^8-1)*2^8) w v
  have fit : x < W := withField_lt (by decide)
  have value : fieldOf 8 (2^8-1) x = v := field_same 8 (by decide) small
  have high : fieldOf 16 (2^240-1) x = fieldOf 16 (2^240-1) w :=
    field_other 8 240 (by decide) small
  have low : fieldOf 0 (2^8-1) x = fieldOf 0 (2^8-1) w :=
    field_other 8 8 (by decide) small
  rw [field_value _ _ _ (by decide), field_value _ _ _ (by decide)] at low
  rw [field_value _ _ _ (by decide)] at value
  rw [field_value _ _ _ (by decide), field_value _ _ _ (by decide)] at high
  change x = _
  unfold W at lt fit
  omega

private theorem dropped_twice (w : Nat) : dropped (dropped w) = dropped w := by unfold dropped; omega
private theorem approved_lt {w : Nat} (lt : w < W) : approved w < W := by
  unfold approved W
  unfold W at lt
  omega
private theorem approved_twice (w : Nat) : approved (approved w) = approved w := by unfold approved; omega
private theorem cancelled_iff (w : Nat) : OrderStatus.isCancelled.of w = w / 2^8 % 2^8 := by
  exact field_value w 8 8 (by decide)
private theorem dropped_is (w : Nat) : OrderStatus.isCancelled.of (dropped w) = 1 := by
  rw [cancelled_iff]; unfold dropped; omega
private theorem approved_is (w : Nat) : OrderStatus.isCancelled.of (approved w) = OrderStatus.isCancelled.of w := by
  rw [cancelled_iff, cancelled_iff]; unfold approved; omega
private theorem dropped_parts (w : Nat) : dropped w / 2^16 = w / 2^16 := by unfold dropped; omega
private theorem approved_parts (w : Nat) : approved w / 2^16 = w / 2^16 := by unfold approved; omega

section
variable {allowed : Allowed} {cd : TxCall} {s : Own}

private theorem Each.refl {P : Nat → Nat → Prop} {f : Nat → Nat} : Each cd P f s s := fun _ _ => .inl rfl

/-- One more status goes through `f`. -/
private theorem Each.step {P : Nat → Nat → Prop} {f : Nat → Nat} {t u : Own} {order : Nat} (h : Each cd P f s t)
    (twice : ∀ w, f (f w) = f w) (now : P order (t.slot (statusAt cd order) % W))
    (back : ∀ w, P order (f w) → P order w)
    (new : u.slot (statusAt cd order) % W = f (t.slot (statusAt cd order) % W)) (rest : But (statusAt cd order) t u) :
    Each cd P f s u := by
  intro k lt
  by_cases at_ : k = statusAt cd order
  · subst at_
    refine .inr ⟨order,rfl,?_,?_⟩
    · rcases h _ lt with e | ⟨_,_,_,e⟩
      · exact e ▸ now
      · exact back _ (e ▸ now)
    · rcases h _ lt with e | ⟨_,_,_,e⟩
      · rw [new, e]
      · rw [new, e, twice]
  · rcases h k lt with e | ⟨other,is,p,e⟩
    · exact .inl ((rest k lt at_).trans e)
    · exact .inr ⟨other,is,p,(rest k lt at_).trans e⟩

tx_derive OnlyReads for arrayAt, offerHash, considerationHash, deriveOrderHash,
  assertConsiderationLengthAndGetOrderHash, Seaport.enum

private instance {n p : Nat} : Quiet false (emitOrderValidated n p) := by
  unfold emitOrderValidated; infer_instance

/-- The word of the calldata at `at_`. -/
private def given (cd : TxCall) (at_ : Nat) : Nat := cd.toCall at_

/-- The hash of an order names its offerer and its zone. -/
private theorem hash_goes {p total counter : Nat} : Goes allowed cd s (deriveOrderHash p total counter) fun h t => t = s ∧
    ∃ rest, h = cd.chain.hash (wordsBytes (ORDER_TYPEHASH :: given cd p :: given cd (wadd p o_zone) :: rest)) % W := by
  unfold deriveOrderHash
  refine .read fun _ => .read fun _ => .read fun _ => .read fun _ => ?_
  refine .look (v := given cd p) rfl (.look (v := given cd (wadd p o_zone)) rfl ?_)
  repeat refine Goes.read fun _ => ?_
  exact ⟨rfl,_,rfl⟩

private theorem mine {from_ zone kind : Nat} (h : boolWord (decide (kind = 4 ∨ (cd.sender ≠ from_ ∧ cd.sender ≠ zone))) = 0) :
    cd.sender = from_ ∨ cd.sender = zone := by
  by_cases a : cd.sender = from_
  · exact .inl a
  by_cases b : cd.sender = zone
  · exact .inr b
  simp [boolWord,a,b] at h

/-- OR-ing a failed authorization into the accumulator cannot be undone. -/
private theorem valid_step {invalid : U256} {b : Bool}
    (ok : (Word256.ofNat (wor invalid.val (boolWord b)) : U256).val = 0) :
    invalid.val = 0 ∧ boolWord b = 0 := by
  have small : boolWord b < W := by cases b <;> decide
  change (invalid.val ||| boolWord b) % 2^256 = 0 at ok
  rw [Nat.mod_eq_of_lt (Nat.or_lt_two_pow invalid.bound small)] at ok
  exact Nat.or_eq_zero_iff.mp ok

private theorem set_validated {q : Nat} {b : Bool} :
    Goes allowed cd s (OrderStatus.isValidated.setAt ⟨q⟩ b) fun _ t =>
      t = s.sstore q (s.slot q % W - s.slot q % W % 2^8 + boolWord b) := by
  have small : boolWord b < 2^8 := by cases b <;> decide
  rw [← low_byte (Nat.mod_lt _ (by decide)) small]
  change Goes _ _ _ (Tx.readSlot q >>= fun w => Tx.sstore q (withField 0 _ w.val (boolWord b))) _
  exact .look (v := ⟨s.slot q % W,Nat.mod_lt _ (by decide)⟩) rfl Goes.sstore

private theorem set_cancelled {q : Nat} :
    Goes allowed cd s (OrderStatus.isValidated.setAt ⟨q⟩ false >>= fun _ =>
      OrderStatus.isCancelled.setAt ⟨q⟩ true) fun _ t =>
      t.slot q % W = dropped (s.slot q % W) ∧ But q s t ∧ Still s t := by
  refine set_validated.bind fun _ t e => ?_
  subst t
  change Goes _ _ _ (Tx.readSlot q >>= fun w => Tx.sstore q (withField 8 (W-1-(2^8-1)*2^8) w.val 1)) _
  let w := s.slot q % W
  have lt : w < W := Nat.mod_lt _ (by decide)
  let a := w - w % 2^8 + boolWord false
  refine .look (v := ⟨(s.sstore q a).slot q % W,Nat.mod_lt _ (by decide)⟩) rfl (Goes.sstore.mono ?_)
  rintro _ _ rfl
  refine ⟨?_,fun k _ ne => ?_,fun _ _ => rfl⟩
  · rw [Own.slot_sstore, ite_eq_left rfl]
    change withField 8 (W-1-(2^8-1)*2^8) ((s.sstore q a).slot q % W) 1 % W = dropped w
    rw [Own.slot_sstore, ite_eq_left rfl, next_byte (Nat.mod_lt a (by decide)) (v := 1) (by decide)]
    change ((a % W - a % W % 2^16 + 1 * 2^8 + a % W % 2^8) % W) = dropped w
    dsimp [a,boolWord,dropped,W]
    unfold W at lt
    omega
  · rw [Own.slot_sstore, ite_eq_right ne, Own.slot_sstore, ite_eq_right ne]

private theorem cancel_goes : Goes allowed cd s cancel fun _ t =>
    s.temp REENTRANCY_GUARD_SLOT % W = 0 ∧ Each cd (fun order _ => Mine cd order) dropped s t ∧ Still s t := by
  unfold cancel assertNonReentrant
  refine .read fun ⟨orders,count⟩ => ?_
  dsimp only
  refine .assoc (.look (v := s.temp REENTRANCY_GUARD_SLOT % W) rfl (.req fun free => ?_))
  replace free := of_decide_eq_true free
  refine Goes.bind (Goes.loop (fun (invalid : U256) t => Still s t ∧
      (invalid.val = 0 → Each cd (fun order _ => Mine cd order) dropped s t)) ⟨fun _ _ => rfl,fun _ => .refl⟩ ?_) ?_
  · intro i invalid t h
    refine .read fun offset => .read fun _ => .read fun _ => ?_
    let p := wadd orders offset
    refine .look (v := given cd p) rfl (.look (v := given cd (wadd p o_zone)) rfl ?_)
    refine .read fun kind => .read fun _ => ?_
    let bad := decide (kind = 4 ∨ (cd.sender ≠ given cd p ∧ cd.sender ≠ given cd (wadd p o_zone)))
    refine .look (v := boolWord bad) rfl ?_
    refine .read fun _ => .read fun _ => .read fun _ => ?_
    refine hash_goes.bind fun order _ horder => ?_
    obtain ⟨rfl,rest,hash⟩ := horder
    let key := (Word256.ofNat order : Bytes32).val
    refine .look (v := ⟨statusAt cd key⟩) rfl ?_
    rw [← Tx.bind_assoc]
    refine set_cancelled.bind fun _ u hu => ?_
    refine (Quiet.log (guard := false)).ends allowed cd u (by simp [Shut]) |>.bind fun _ v e => ?_
    refine Goes.done ⟨fun k lt => (e.temp k lt).trans ((hu.2.2 k lt).trans (h.1 k lt)),fun ok => ?_⟩
    obtain ⟨prev,auth⟩ := valid_step (invalid := invalid) (b := bad) ok
    have own : Mine cd key := by
      refine ⟨_,_,rest,?_,mine auth⟩
      change order % W = _
      rw [hash,Nat.mod_mod]
    exact (h.2 prev).step dropped_twice own (fun _ a => a)
      ((e.slot _ hashPair_lt).trans hu.1) fun k lt ne => (e.slot k lt).trans (hu.2.1 k lt ne)
  · intro invalid t h
    exact .req fun none => .done ⟨free,h.2 (congrArg Word256.val (of_decide_eq_true none)),h.1⟩

private theorem live_status {order : Bytes32} :
    Goes allowed cd s (verifyOrderStatus order) fun a t =>
      a.base = statusAt cd order.val ∧ OrderStatus.isCancelled.of (s.slot a.base % W) ≠ 1 ∧ t = s := by
  unfold verifyOrderStatus
  refine .look (v := ⟨statusAt cd order.val⟩) rfl ?_
  refine .look (v := decide (OrderStatus.isCancelled.of (s.slot (statusAt cd order.val) % W) = 1)) rfl (.req fun live => ?_)
  refine .read fun _ => .read fun _ => .read fun _ => .done ⟨rfl,?_,rfl⟩
  simpa using live

private theorem Goes.unlocked {α β : Type} {x : Tx α} [h : Quiet false x] {f : α → Tx β} {T : β → Own → Prop}
    (g : ∀ a t, Own.Same s t → Goes allowed cd t (f a) T) :
    Goes allowed cd s (x >>= f) T := (h.ends allowed cd s (by simp [Shut])).bind g

private theorem validate_all_goes : Goes allowed cd s validate fun _ t => s.temp REENTRANCY_GUARD_SLOT % W = 0 ∧
    Each cd (fun _ status => OrderStatus.isCancelled.of status ≠ 1) approved s t ∧ Still s t := by
  unfold validate assertNonReentrant
  refine .read fun ⟨orders,length⟩ => ?_
  dsimp only
  refine .assoc (.look (v := s.temp REENTRANCY_GUARD_SLOT % W) rfl (.req fun free => ?_))
  replace free := of_decide_eq_true free
  refine Goes.bind (Goes.loop (fun _ t =>
      Each cd (fun _ status => OrderStatus.isCancelled.of status ≠ 1) approved s t ∧ Still s t) ⟨.refl,fun _ _ => rfl⟩ ?_) ?_
  · intro i _ t h
    refine .read fun _ => .read fun _ => .read fun _ => .read fun _ => ?_
    split
    · refine .read fun order => live_status.bind fun status _ live => ?_
      obtain ⟨base,open_,rfl⟩ := live
      refine .read fun _ => ?_
      split
      · repeat refine Goes.read fun _ => ?_
        refine Goes.unlocked fun _ u e => ?_
        refine set_validated.bind fun _ v ev => ?_
        subst v
        refine Goes.unlocked fun _ z ez => ?_
        refine Goes.done ⟨?_,fun k lt => (ez.temp k lt).trans ((e.temp k lt).trans (h.2 k lt))⟩
        rw [base] at open_
        refine h.1.step approved_twice open_ (fun w h => by rwa [approved_is] at h) ?_ ?_
        · let key := statusAt cd (Word256.ofNat order : Bytes32).val
          rw [ez.slot key hashPair_lt, Own.slot_sstore, base, ite_eq_left rfl, e.slot key hashPair_lt]
          exact Nat.mod_eq_of_lt (approved_lt (Nat.mod_lt _ (by decide)))
        · intro k lt ne
          rw [ez.slot k lt, Own.slot_sstore, base, ite_eq_right ne, e.slot k lt]
      · exact .done h
    · exact .done h
  · exact fun _ t h => .done ⟨free,h⟩
end

/-! ### Every call -/

section
variable {cd : TxCall} {s : Own}

private theorem fill_refused {allowed : Allowed} (on : Guarded s) :
    Goes allowed cd s validateAndFulfillBasicOrder fun _ _ => False := by
  unfold validateAndFulfillBasicOrder
  repeat refine Goes.read fun _ => ?_
  unfold prepareBasicFulfillment
  exact .assoc (guard_refuses on)

private instance {d c : Nat} : OnlyReads (returnBytes (encoded [.ofBytes (bytesOf 3 0x312e36), .word d, .word c])) :=
  ⟨fun _ _ => .inl ⟨_,trivial,ite_eq_left (by
    simp [encoded,Arg.ofBytes,Arg.head,Arg.tails,wordsBytes_length,Kernel.bytesOf_length,Tx.padding])⟩⟩
private instance : OnlyReads information := by unfold information; infer_instance
private instance : OnlyReads getOrderHash := by unfold getOrderHash structAt; infer_instance

/-- What a call of the table runs is a fill, one of three others that write, or
    something that only reads. -/
private theorem calls {P : Run → Prop} (fails : ∀ e, P (.reverts e)) (fills : P (validateAndFulfillBasicOrder cd s))
    (counts : P (increments cd s)) (cancels : P (cancel cd s)) (validates : P (validate cd s))
    (reads : ∀ x : Tx (List Nat), OnlyReads x → P (x cd s)) : P (dispatch cd s) := by
  tx_methods raw using P
  · exact fills
  · exact fills
  · exact counts
  · exact reads (getOrderStatus xs.1).toTx inferInstance
  · exact reads ((getCounter xs.1).toTx >>= fun x => pure [x.val]) inferInstance
  · exact reads information inferInstance
  · exact reads ((getContractOffererNonce xs.1).toTx >>= fun x => pure [x.val]) inferInstance
  · exact cancels
  · exact validates
  · exact reads getOrderHash inferInstance
  · exact reads (__activateTstore >>= fun _ => pure []) (by unfold __activateTstore; infer_instance)
  · exact reads name.toTx inferInstance
  · intro f h
    cases h
    exact reads (External.quiet receive_) (by unfold External.quiet receive_ assertAcceptingNativeTokens; infer_instance)
  · exact fails []

private theorem held_effects : Run.wp Held (dispatch cd s) (Leaves fun t => Effect cd s t ∧ Still s t) :=
  calls (P := (Run.wp Held · _)) (fun _ => trivial) (fill_goes.leaves fun _ _ h => h.effect)
    (increments_goes.leaves fun _ _ h => h.2 ▸ ⟨raised_effect,fun _ _ => rfl⟩)
    (cancel_goes.leaves fun _ _ h => ⟨.cancelled h.2.1,h.2.2⟩) (validate_all_goes.leaves fun _ _ h => ⟨.validated h.2.1,h.2.2⟩)
    fun _ h => (Goes.reads h).leaves fun _ _ e => e ▸ ⟨.none fun _ _ => rfl,fun _ _ => rfl⟩
end

/-- While an order is being filled, a call that commits has left the state as it
    was, whatever it is and whatever the callees answer. -/
theorem guarded (allowed : Allowed) (cd : TxCall) (s : Own) (on : Guarded s) :
    Run.wp allowed (dispatch cd s) (Leaves (· = s)) :=
  calls (P := (Run.wp allowed · _)) (fun _ => trivial) ((fill_refused on).leaves fun _ _ h => h.elim)
    (increments_goes.leaves fun _ _ h => absurd (h.1.symm.trans on) (by decide))
    (cancel_goes.leaves fun _ _ h => absurd (h.1.symm.trans on) (by decide))
    (validate_all_goes.leaves fun _ _ h => absurd (h.1.symm.trans on) (by decide))
    fun _ h => (Goes.reads h).leaves fun _ _ e => e

/-- So a callee that changes the storage of Seaport only by calling Seaport does
    not change it while the guard is set. -/
private theorem reentered_held {q : Question} {s : Own} {a : q.Answer} (h : Reentered dispatch q s a) : Held q s a :=
  fun on => (h.keeps (I := fun t => Own.Same s t) (fun same e => e.trans same)
    (fun cd t e => (guarded (Preserves _) cd t (on.same e)).leaves fun _ is => is ▸ e)) .refl

/-- What a call that commits has done to the storage, and that transient storage
    is as it was, the guard with it. -/
theorem effects (cd : TxCall) (s : Own) :
    Run.wp (Reentered dispatch) (dispatch cd s) (Leaves fun t => Effect cd s t ∧ Still s t) :=
  Run.wp_mono (fun _ _ _ h => reentered_held h) (fun _ h => h) held_effects

/-! ### What follows for one order and for one account -/

/-- Of an order from status `a` to status `b`: as much of it is filled, and it is
    cancelled if it was. -/
def Settled (a b : Nat) : Prop := b / 2^16 = a / 2^16 ∧ (OrderStatus.isCancelled.of a = 1 → OrderStatus.isCancelled.of b = 1)

/-- A status that is cancelled or filled in any part is not `Open`. -/
theorem spent_stays {cd : TxCall} {s t : Own} {order : Nat} (h : Effect cd s t)
    (spent : ¬ Open (s.slot (statusAt cd order) % W)) (apart : statusAt cd order ≠ counterAt cd cd.sender) :
    Settled (s.slot (statusAt cd order) % W) (t.slot (statusAt cd order) % W) := by
  have same {a b : Nat} (e : b = a) : Settled a b := e ▸ ⟨rfl,fun h => h⟩
  cases h with
  | none all => exact same (all _ hashPair_lt)
  | counter _ rest => exact same (rest _ hashPair_lt apart)
  | filled other before _ rest => exact same (rest _ hashPair_lt fun e => spent (e ▸ before))
  | cancelled each =>
    rcases each _ hashPair_lt with e | ⟨_,_,_,e⟩
    · exact same e
    · exact e ▸ ⟨dropped_parts _,fun _ => dropped_is _⟩
  | validated each =>
    rcases each _ hashPair_lt with e | ⟨_,_,live,e⟩
    · exact same e
    · exact e ▸ ⟨approved_parts _,fun h => absurd h live⟩

theorem others_stay {cd : TxCall} {s t : Own} {who : Nat} (h : Effect cd s t)
    (other : counterAt cd who ≠ counterAt cd cd.sender) :
    t.slot (counterAt cd who) % W = s.slot (counterAt cd who) % W ∨
      ∃ order, counterAt cd who = statusAt cd order ∧ t.slot (statusAt cd order) % W ≠ s.slot (statusAt cd order) % W := by
  by_cases same : t.slot (counterAt cd who) % W = s.slot (counterAt cd who) % W
  · exact .inl same
  right
  have clash (order) (eq : counterAt cd who = statusAt cd order) :
      t.slot (statusAt cd order) % W ≠ s.slot (statusAt cd order) % W := eq ▸ same
  cases h with
  | none all => exact absurd (all _ hashPair_lt) same
  | counter _ rest => exact absurd (rest _ hashPair_lt other) same
  | filled order _ _ rest =>
    have eq : counterAt cd who = statusAt cd order := Decidable.byContradiction (fun ne => same (rest _ hashPair_lt ne))
    exact ⟨order,eq,clash _ eq⟩
  | cancelled each | validated each =>
    obtain ⟨order,eq,_⟩ := (each _ hashPair_lt).resolve_left same
    exact ⟨order,eq,clash _ eq⟩

axioms_within [propext, Quot.sound] for
  increments_free increments_refused guarded effects spent_stays
  others_stay

end SeaportSpec
