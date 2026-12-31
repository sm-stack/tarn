-- SPDX-License-Identifier: GPL-2.0-or-later
/- What a call does to a pool that is locked, that has a price or that the sender
   does not own, and what `slot0` answers. It says nothing of the amounts that a
   swap or a position pays, and nothing of what a pool can owe.
   Each claim is of Main.lean first and then of the deployed codes. -/
import Statements
import Tarn.Tx.Spec.Auto
import Tarn.Tx.Spec.Methods

set_option maxRecDepth 16000
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 400000

namespace PoolSpec
open Tarn hiding dispatch
open Tarn.Tx Tarn.Surface
open Tarn.EVM (RunsBundle)

/-! ### What the claims say -/

/-- The lock is taken: the byte `unlocked` of `slot0` is not 1. -/
def Locked (s : Own) : Prop := wand (wshr 240 (s.slot 0 % W)) 255 ≠ 1

/-- `initialize` was called: `sqrtPriceX96` is not zero. -/
def Priced (s : Own) : Prop := wand (s.slot 0 % W) (2^160-1) ≠ 0

/-- No static call is answered with the address of the sender. The first one of a
    method for the owner asks the factory who that is. -/
def Stranger (cd : TxCall) : Allowed := fun q _ a => match q, a with
  | .static .., (_,data) => replyAt data 0 ≠ cd.sender
  | _, _ => True

/-- The call names this selector. -/
def Selects (cd : TxCall) (selector : Nat) : Prop := wshr 224 (cd.toCall 0) = selector

/-- `n` bits of the word `w` from bit `at_` on. -/
def bits (n at_ w : Nat) : Nat := wand (wshr at_ w) (2^n-1)

/-- The original `Oracle.lte` compares directly when neither timestamp
    predates the last wrap. A 32-bit clock leaves room for the same epoch
    adjustment on both sides, so that shortcut does not change the answer. -/
theorem lte_original (time a b : U256) (clock : time.val < 2^32) :
    lte time a b = if a ≤ time ∧ b ≤ time then decide (a ≤ b) else
      let wrapped (x : U256) := if time < x then x else more x (FullMath.word (2^32) (by decide))
      decide (wrapped a ≤ wrapped b) := by
  by_cases h : a ≤ time ∧ b ≤ time
  · have ha : a.val ≤ time.val := h.1
    have hb : b.val ≤ time.val := h.2
    rw [ite_eq_left h]
    simp only [lte, ite_eq_right (show ¬ time < a from Nat.not_lt.mpr ha),
      ite_eq_right (show ¬ time < b from Nat.not_lt.mpr hb), decide_eq_decide]
    change Nat.le ((a.val + 2^32) % 2^256) ((b.val + 2^32) % 2^256) ↔ a.val ≤ b.val
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    exact Nat.add_le_add_iff_right
  · rw [ite_eq_right h]
    rfl

/-! ### Steps -/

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
private theorem Goes.stops {b : Bool} {e : List Nat} {f : Unit → Tx β} (g : b = false) :
    Goes allowed cd s (Core.req b e >>= f) T := by subst g; unfold Core.req; trivial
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

/-! ### The lock -/

section
variable {allowed : Allowed} {cd : TxCall} {s : Own}

private theorem unlocked_reads : (liftM Pool.unlocked.get : Tx Bool) cd s =
    RunWith.pure (decide (wand (wshr 240 (s.slot 0 % W)) 255 = 1)) s := rfl
private theorem price_reads : (liftM Pool.sqrtPriceX96.get : Tx U256) cd s =
    RunWith.pure (U256.field 0 (2^160-1) ⟨s.slot 0 % W,Nat.mod_lt _ (by decide)⟩) s := rfl

private theorem lock_stops {β : Type} {f : Unit → Tx β} {T : β → Own → Prop} (on : Locked s) :
    Goes allowed cd s (lock >>= f) T := by
  unfold lock
  rw [Tx.bind_assoc]
  exact .look unlocked_reads (by rw [Tx.bind_assoc]; exact .stops (decide_eq_false on))

private theorem initialize_stops {x : U256} {Q : Unit → Own → Prop} (priced : Priced s) :
    Goes allowed cd s (initialize_ x) Q := by
  unfold initialize_
  refine .look price_reads (.stops (decide_eq_false fun h => priced ?_))
  have := (field_zero ..).mp h
  simpa [fieldOf, wshr] using this

private instance : OnlyReads noDelegateCall := by unfold noDelegateCall; infer_instance

private theorem swap_stops {to : Address} {down : Bool} {amount : I256} {limit : U256}
    {data : Tx.CallBytes} {Q : List Nat → Own → Prop}
    (on : Locked s) : Goes allowed cd s (swap to down amount limit data) Q := by
  unfold swap
  refine .read fun _ => .read fun _ => .read fun _ => .read fun _ => .read fun _ => .read fun _ => .read fun _ =>
    .read fun _ => ?_
  exact .look unlocked_reads (.stops (decide_eq_false on))
end

/-! ### What only reads -/

private instance {s : Nat} : OnlyReads (Tx.argument s) := ⟨fun _ _ => .inl ⟨_,trivial,rfl⟩⟩
private instance : OnlyReads (Core.callSize : Tx Nat) := by unfold Core.callSize; infer_instance
private instance {a : CallArray U256} {i : Nat} : OnlyReads (a.item i : Tx U256) := by infer_instance
private instance : OnlyReads secondsAgosArgument := by unfold secondsAgosArgument; infer_instance
private instance {t i l : U256} {k : I24} : OnlyReads (observeNow t k i l) := by unfold observeNow; infer_instance
private instance {a b : Reading} {t : U256} : OnlyReads (between a b t) := by unfold between; infer_instance
private instance {t a i c : U256} : OnlyReads (searchObservation t a i c) := by
  unfold searchObservation; infer_instance
private instance {t a i l c : U256} {k : I24} : OnlyReads (observeSingle t a k i l c) := by
  unfold observeSingle; dsimp only
  repeat' first
    | infer_instance
    | with_reducible refine OnlyReads.branch (h := ?_) (g := ?_)
    | with_reducible refine OnlyReads.bind (h := ?_) (g := fun _ => ?_)
private instance {a b : I24} : OnlyReads (checkTicks a b) := by unfold checkTicks; infer_instance
private instance snapshot_reads {a b : I24} : OnlyReads (snapshotCumulativesInside a b) := by
  unfold snapshotCumulativesInside; infer_instance
private instance observations_reads {i : U256} : OnlyReads (observations i) := by unfold observations; infer_instance
private instance {xs ys : List Nat} : OnlyReads (returnBytes (wordsBytes xs ++ wordsBytes ys)) := ⟨fun _ _ =>
  .inl ⟨_,trivial,ite_eq_left (by
    rw [List.length_append, wordsBytes_length, wordsBytes_length, ← Nat.mul_add]; exact Nat.mul_mod_right ..)⟩⟩
private instance : OnlyReads observe := by unfold observe; infer_instance

/-! ### Every call -/

/-- While the pool is locked, a call that commits has left the state as it was,
    whatever it is and whatever the callees answer. -/
theorem guarded (allowed : Allowed) (cd : TxCall) (s : Own) (on : Locked s) (priced : Priced s) :
    Run.wp allowed (dispatch cd s) (Leaves (· = s)) := by
  have stops {x : Tx (List Nat)} (h : Goes allowed cd s x fun _ _ => False) :
      Run.wp allowed (x cd s) (Leaves (· = s)) :=
    h.leaves fun _ _ h => h.elim
  have reads (x : Tx (List Nat)) (h : OnlyReads x) : Run.wp allowed (x cd s) (Leaves (· = s)) :=
    (Goes.reads h).leaves fun _ _ e => e
  have word {α : Type} (x : View α) (f : α → List Nat) :
      Run.wp allowed ((x.toTx >>= fun a => pure (f a)) cd s) (Leaves (· = s)) :=
    reads _ inferInstance
  have bounded (x : View U256) (n : Nat) :
      Run.wp allowed ((x.toTx >>= fun a => Core.req (decide (a.val ≤ n)) [] >>= fun _ => pure [a.val]) cd s)
      (Leaves (· = s)) := reads _ inferInstance
  refine External.dispatch_all (P := (Run.wp allowed · _)) (fun _ => trivial) ?_
  simp only [dispatch.methods, List.forall_mem_cons]
  refine ⟨?swap,?mint,?burn,?collect,?flash,?slot0,?liquidity,?positions,?ticks,?bitmap,?observations,?observe,
    ?snapshot,?growth0,?growth1,?fees,?first,?grow,?setFee,?collectFee,?factory,?token0,?token1,?fee,?spacing,
    ?most,nofun⟩ <;> intro _ xs _
  case swap => exact stops (.read fun _ => swap_stops on)
  case mint => exact stops (.read fun _ => by unfold mint; exact lock_stops on)
  case burn => exact stops (by unfold burn; exact lock_stops on)
  case collect => exact stops (by unfold collect; exact lock_stops on)
  case collectFee => exact stops (by unfold collectProtocol; exact lock_stops on)
  case flash => exact stops (.read fun _ => by unfold External.quiet flash; rw [Tx.bind_assoc]; exact lock_stops on)
  case grow => exact stops (by
    unfold External.quiet increaseObservationCardinalityNext; rw [Tx.bind_assoc]
    exact lock_stops on)
  case setFee => exact stops (by
    unfold External.quiet setFeeProtocol; rw [Tx.bind_assoc]
    exact lock_stops on)
  case first => exact stops ((initialize_stops (Q := fun _ _ => False) priced).bind fun _ _ h => h.elim)
  case slot0 => exact reads slot0.toTx inferInstance
  case positions => exact reads (positions xs.1).toTx inferInstance
  case ticks => exact reads (ticks xs.1).toTx inferInstance
  case fees => exact reads protocolFees.toTx inferInstance
  case observations => exact reads _ (observations_reads (i := xs.1))
  case observe => exact reads observe inferInstance
  case snapshot => exact reads _ (snapshot_reads (a := xs.1) (b := xs.2.1))
  case liquidity => exact bounded liquidity _
  case bitmap => exact word (tickBitmap xs.1) fun x => [x.val]
  case growth0 => exact word feeGrowthGlobal0X128 fun x => [x.val]
  case growth1 => exact word feeGrowthGlobal1X128 fun x => [x.val]
  case factory => exact word factory fun x => [x.val]
  case token0 => exact word token0 fun x => [x.val]
  case token1 => exact word token1 fun x => [x.val]
  case fee => exact bounded fee _
  case spacing => exact word tickSpacing fun x => [x.val]
  case most => exact bounded maxLiquidityPerTick _

/-- info: 'PoolSpec.guarded' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms guarded

/-! ### One method -/

/-- A pool that has a price takes no other. -/
theorem initialize_once (cd : TxCall) (s : Own) (named : Selects cd 0xf637731d) (priced : Priced s) :
    ∃ e, dispatch cd s = .reverts e := by
  refine External.dispatch_all (P := fun r => ∃ e, r = .reverts e) (fun e => ⟨e,rfl⟩) ?_
  simp only [dispatch.methods, List.forall_mem_cons]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?first,?_,?_,?_,?_,?_,?_,?_,?_,?_,nofun⟩ <;> intro sel xs _
  case first =>
    refine ⟨AI,?_⟩
    show External.quiet (initialize_ _) cd s = _
    unfold External.quiet initialize_
    rw [Tx.bind_assoc, Tx.bind_apply, price_reads]
    refine Ran.stopped (Ran.stopped (Ran.refuses (decide_eq_false fun h => priced ?_)))
    simpa [fieldOf, wshr] using (field_zero ..).mp h
  all_goals exact absurd (named.symm.trans sel) (by decide)

private theorem lock_goes {allowed : Allowed} {cd : TxCall} {s : Own} : Goes allowed cd s lock fun _ _ => True := by
  unfold lock
  refine .read fun _ => .read fun _ => ?_
  show Goes allowed cd s (Tx.readSlot 0 >>= fun old => sstore 0 _) _
  refine .read fun _ => ?_
  unfold Goes Tx.sstore Tx.write
  split <;> trivial

private theorem owner_stops {β : Type} {cd : TxCall} {s : Own} {f : Unit → Tx β} {T : β → Own → Prop} :
    Goes (Stranger cd) cd s (onlyFactoryOwner >>= f) T := by
  unfold onlyFactoryOwner
  simp only [Tx.bind_assoc]
  refine .look (v := cd.sender) rfl (.read fun _ => Goes.bind
    (Q := fun o _ => o ≠ Address.ofWord cd.sender) ?_ fun o t ne => ?_)
  · unfold Goes IFactory.owner
    rintro ⟨ok,data⟩ other
    cases ok
    · trivial
    · show RunWith.ends _ (Asking.run s ((Core.req (decide (32 ≤ data.length % W)) [] >>= fun _ =>
        Query.replyWord data 0 >>= fun w =>
        Core.req (decide (w.val ≤ 2^160-1)) [] >>= fun _ => pure (Address.ofWord w.val) : Query Address) cd s)) _ _
      have req (b : Bool) (k : Unit → Query Address) :
          (Core.req b [] >>= k) cd s = if b then k () cd s else .error [] := by
        unfold Core.req; cases b <;> rfl
      rw [req]
      split
      · show RunWith.ends _ (Asking.run s ((if 0 + 32 ≤ data.length then Asking.ok _ else .halts).bind fun w => _)) _ _
        split
        · show RunWith.ends _ (Asking.run s ((Core.req (decide (replyAt data 0 ≤ 2^160-1)) [] >>= fun _ =>
            pure (Address.ofWord (replyAt data 0)) : Query Address) cd s)) _ _
          rw [req]
          split
          next small =>
            intro e
            have small := of_decide_eq_true small
            have := congrArg Address.val e
            rw [address_val (Nat.lt_of_le_of_lt small (by decide)), address_val (sender_lt cd)] at this
            exact other this
          · trivial
        · trivial
      · trivial
  · exact .stops (decide_eq_false fun e => ne e.symm)

/-- Whoever is not the owner of the factory neither sets the protocol's part of
    the fees nor takes it. -/
theorem owner_only (cd : TxCall) (s : Own) (named : Selects cd 0x8206a4d1 ∨ Selects cd 0x85b66729) :
    Run.wp (Stranger cd) (dispatch cd s) (Leaves fun _ => False) := by
  have stops {x : Tx (List Nat)} (h : Goes (Stranger cd) cd s x fun _ _ => False) :
      Run.wp (Stranger cd) (x cd s) (Leaves fun _ => False) := h.leaves fun _ _ h => h
  refine External.dispatch_all (P := (Run.wp (Stranger cd) · _)) (fun _ => trivial) ?_
  simp only [dispatch.methods, List.forall_mem_cons]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?setFee,?collectFee,?_,?_,?_,?_,?_,?_,nofun⟩ <;> intro sel xs _
  case setFee => exact stops (by
    unfold External.quiet setFeeProtocol; rw [Tx.bind_assoc]
    exact lock_goes.bind fun _ _ _ => by
      rw [Tx.bind_assoc]; exact owner_stops)
  case collectFee => exact stops (by unfold collectProtocol; exact lock_goes.bind fun _ _ _ => owner_stops)
  all_goals
    have other {n : Nat} (h : Selects cd n) := h.symm.trans sel
    exact named.elim (fun h => absurd (other h) (by decide)) fun h => absurd (other h) (by decide)

/-- `slot0` is seven fields of the first slot. -/
theorem slot0_reads (cd : TxCall) (s : Own) (named : Selects cd 0x3850c7bd) (free : callValue cd.toCall = 0)
    (size : 4 ≤ dataSize cd.toCall) : dispatch cd s = .pure
      (let w := s.slot 0 % W
       [bits 160 0 w,sarW 232 (wshl 72 w),bits 16 184 w,bits 16 200 w,bits 16 216 w,bits 8 232 w,
        boolWord (decide (bits 8 240 w = 1))]) s := by
  refine (External.dispatch_hit (m := dispatch.methods[5]) dispatch.distinct (List.getElem_mem _) named
    (.inr free) size rfl).trans ?_
  rfl

/-- info: 'PoolSpec.initialize_once' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms initialize_once
/-- info: 'PoolSpec.owner_only' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms owner_only
/-- info: 'PoolSpec.slot0_reads' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms slot0_reads

/-! ### The same, of the deployed codes -/

section
variable {cd : TxCall} {words : List Nat} (d : Deployed cd words) (s : Own)
include d

/-- While the pool is locked, no call that commits changes its state. -/
theorem runtime_guarded (allowed : Allowed) (on : Locked s) (priced : Priced s) :
    ∃ r, RunsBundle cd s (Verified.code ++ words) r ∧ Run.wp allowed r (Leaves (· = s)) :=
  ⟨_,split d s,guarded allowed cd s on priced⟩

/-- A pool that has a price takes no other. -/
theorem runtime_initialize_once (named : Selects cd 0xf637731d) (priced : Priced s) :
    ∃ e, RunsBundle cd s (Verified.code ++ words) (.reverts e) :=
  let ⟨e,h⟩ := initialize_once cd s named priced
  ⟨e,h ▸ split d s⟩

/-- Only the owner of the factory sets the protocol's part of the fees or takes it. -/
theorem runtime_owner_only (named : Selects cd 0x8206a4d1 ∨ Selects cd 0x85b66729) :
    ∃ r, RunsBundle cd s (Verified.code ++ words) r ∧ Run.wp (Stranger cd) r (Leaves fun _ => False) :=
  ⟨_,split d s,owner_only cd s named⟩

/-- `slot0` returns seven fields of the first slot and changes nothing. -/
theorem runtime_slot0 (named : Selects cd 0x3850c7bd) (free : Tarn.callValue cd.toCall = 0)
    (size : 4 ≤ Tarn.dataSize cd.toCall) : ∃ out, RunsBundle cd s (Verified.code ++ words) (.pure out s) ∧
      out.length = 7 ∧ out[0]? = some (bits 160 0 (s.slot 0 % Tarn.W)) :=
  ⟨_,slot0_reads cd s named free size ▸ split d s,rfl,rfl⟩
end

/-- info: 'PoolSpec.runtime_guarded' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms runtime_guarded
/-- info: 'PoolSpec.runtime_initialize_once' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms runtime_initialize_once
/-- info: 'PoolSpec.runtime_owner_only' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms runtime_owner_only
/-- info: 'PoolSpec.runtime_slot0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms runtime_slot0
end PoolSpec
