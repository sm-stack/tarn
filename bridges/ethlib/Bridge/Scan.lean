/- A sufficient instruction scan for local Tx frames. Exclude calls,
   external code, GAS and RETURNDATASIZE. PUSH data is never executed. -/
import Bridge.Token

namespace Osaka.Tx
open EthLib.Base EthLib.Execution.Evm Tarn.Tx Tarn
open EthLib.Execution.State (TransactionState)

private def localByte : Tarn.Tx.Op → Bool
  | .retSize => false
  | op => (localOp op).isSome

private def allowed (l : List Nat) : Bool :=
  match extension l with
  | some op => localByte op && decide (width (l.headD 0) = 0)
  | none =>
    match decode l with
    | some (i,_) => decide (i ≠ .staticcall ∧ i ≠ .extcodecopy)
    | none => false

def scan : List Nat → Nat → Bool
  | [], _ => true
  | _ :: t, k+1 => scan t k
  | b :: t, 0 => allowed (b::t) && scan t (width b)

variable {e f : Frame} {cd : TxCall} {s : Own}
private theorem skipped (l : List Nat) (n : Nat) :
    scan l n = scan (l.drop n) 0 := by
  induction n generalizing l with
  | zero => rfl
  | succ n ih => cases l <;> simp [scan, ih]

private theorem jump_scan (l : List Nat) (p k d : Nat)
    (ok : scan l k = true) (hit : elem d (jumpdests l p k) = true) :
    ∃ n, d = p+n ∧ scan (l.drop n) 0 = true := by
  induction l generalizing p k with
  | nil => cases k <;> cases hit
  | cons b t ih =>
    have next (w : Nat) (h : scan t w = true)
        (hd : elem d (jumpdests t (p+1) w) = true) :
        ∃ n, d = p+n ∧ scan ((b :: t).drop n) 0 = true := by
      obtain ⟨n,eq,hs⟩ := ih _ _ h hd
      exact ⟨n+1, by omega, hs⟩
    cases k with
    | succ k => exact next k ok hit
    | zero =>
      have tail := (Bool.and_eq_true_iff.mp ok).2
      rw [jumpdests] at hit
      split at hit
      · rw [elem] at hit
        split at hit
        · exact ⟨0,by omega,ok⟩
        · exact next _ tail hit
      · exact next _ tail hit

set_option maxHeartbeats 2000000 in
private theorem pc_next {cd : Call} {l : List Nat} {i : Instr} {n : Nat} {m a : Machine}
    (no : i ≠ .staticcall) (h : execI cd l i n m = .next a) :
    a.pc = n ∨ isDest l a.pc = true := by
  cases i <;> try contradiction
  all_goals
    rw [execI] at h
    repeat' split at h
  all_goals cases h <;> first | exact Or.inl rfl | exact Or.inr (by assumption)

private theorem fall {l : List Nat} {i : Instr} {n : Nat}
    (ok : scan l 0 = true) (dec : decode l = some (i,n)) :
    scan (l.drop n) 0 = true := by
  cases l with
  | nil => cases dec
  | cons b t =>
    have eq : n = width b + 1 := by
      unfold width
      rw [decode] at dec
      split at dec <;> simp only [*, ite_false] <;>
        repeat' first | split at dec | cases dec | rfl
    rw [eq,List.drop_succ_cons,← skipped]
    exact (Bool.and_eq_true_iff.mp ok).2

private theorem ext_pc {m m' : Tarn.Tx.State} {op : Tarn.Tx.Op} {code : List Nat} {pc : Nat}
    (tag : localByte op = true) (ha : Tarn.Tx.execute cd code m pc op = .next m') :
    m'.pc = pc := by
  unfold Tarn.Tx.execute at ha
  split at ha <;> try cases tag
  all_goals
    try unfold protect at ha
    repeat' split at ha
    all_goals first | contradiction | (cases ha <;> rfl)

private structure Safe (cd : TxCall) (e : Frame) : Prop where
  rel : ∃ s, Rel cd (state e s) e
  full : scan (bytes e.code) 0 = true
  here : scan ((bytes e.code).drop e.pc) 0 = true

private theorem allowed_here {l : List Nat} (h : scan l 0 = true) (ne : l ≠ []) :
    allowed l = true := by
  cases l with
  | nil => contradiction
  | cons => exact (Bool.and_eq_true_iff.mp h).1

private theorem Safe.advance {r : Result} (h : Safe cd e)
    (hs : EthLib.Execution.Evm.step .fusaka e = .ok r) :
    ∃ f, r = .next f ∧ (f.running = true → Safe cd f) := by
  obtain ⟨s,rel⟩ := h.rel
  have here := h.here
  by_cases hp : e.pc < e.code.size
  case neg =>
    simp only [EthLib.Execution.Evm.step,stepWith,dite_eq_right hp] at hs
    cases hs
    exact ⟨_,rfl,by intro bad; cases bad⟩
  have frontEq := front e.code hp
  have ok := allowed_here here (by rw [frontEq]; simp)
  rw [← drop_eq,allowed] at ok
  cases ext : extension (Tarn.drop e.pc (bytes e.code)) with
  | some op =>
    rw [ext] at ok
    obtain ⟨good,small⟩ : localByte op = true ∧ decide (width ((Tarn.drop e.pc (bytes e.code)).headD 0) = 0) = true := Bool.and_eq_true_iff.mp ok
    have tag : (localOp op).isSome = true := by
      unfold localByte at good
      split at good <;> first | contradiction | exact good
    obtain ⟨_,ht⟩ := Option.isSome_iff_exists.mp tag
    obtain ⟨run,sim,eq⟩ := extension_step ext ht
    rw [eq] at hs
    cases hr : run e <;> rw [hr] at hs <;> cases hs
    rename_i f
    refine ⟨f,rfl,fun live => ?_⟩
    obtain ⟨t,ha,next,code,_⟩ := sim rel hr (by intro he; subst op; cases good)
      (by rintro _ ⟨_,_,rfl⟩; cases live)
    have pc : f.pc = e.pc + 1 := ext_pc good ha
    refine ⟨⟨t,next⟩,by rw [code]; exact h.full,?_⟩
    rw [pc,code,← List.drop_drop,frontEq,List.drop_succ_cons,List.drop_zero]
    rw [frontEq,scan] at here
    have tail := (Bool.and_eq_true_iff.mp here).2
    rw [drop_eq,frontEq] at small
    rw [show width e.code[e.pc].toNat = 0 from of_decide_eq_true small] at tail
    exact tail
  | none =>
    rw [ext,drop_eq] at ok
    cases dec : decode ((bytes e.code).drop e.pc) with
    | none => simp [dec] at ok
    | some pair =>
      obtain ⟨i,n⟩ := pair
      have no : i ≠ .staticcall ∧ i ≠ .extcodecopy := by simpa [dec] using ok
      have tail := fall here dec
      rw [← drop_eq] at dec
      cases single_step rel.base rel.env.toInputs (fun eq => absurd eq no.2) dec hs with
      | call hi => exact absurd hi no.1
      | localStep eq effect =>
        cases eq
        refine ⟨_,rfl,fun live => ?_⟩
        have keep := (next_effects rel.base rel.env.toInputs (fun eq => absurd eq no.2)
          dec hs).resolve_left (fun ht => no.1 ht.1)
        generalize hx : execI _ _ _ _ _ = a at effect
        cases effect with
        | done same => exact absurd live (by simp [same.halted])
        | next next code msg =>
          rename_i f _
          have w := World.move (e := e) (f := f) rel.world (congrArg Prod.fst keep.2.2)
          rw [← msg] at w
          refine ⟨⟨s, (show StateRel (view f) f from next.machine ▸ next),rel.env.move msg,w,rfl⟩,by rw [code]; exact h.full,?_⟩
          have pcEq := congrArg Machine.pc next.machine
          simp only [view] at pcEq
          rw [code,← pcEq]
          rcases pc_next no.1 hx with pc | dest
          · rw [pc,← List.drop_drop]; exact tail
          · obtain ⟨k,hk,safe⟩ := jump_scan _ 0 0 _ h.full dest
            rwa [hk,Nat.zero_add]

theorem supported_of_scan {msg : Msg} {t : TransactionState} {u : Substate} {g : Nat}
    (env : Env cd (start msg t u g)) (world : World msg.currentTarget s t u)
    (ok : scan (bytes msg.code) 0 = true) (result : Frame) :
    Supported (start msg t u g) result := by
  have safe {a z : Frame} (vis : Visit (start msg t u g) result a z) (live : a.running = true) :
      Safe cd a := by
    induction vis with
    | start =>
      have rel : StateRel fresh (start msg t u g) := start_rel ..
      exact ⟨⟨s,(show StateRel (view _) _ from rel.machine ▸ rel),env,world,rfl⟩,ok,ok⟩
    | next _ running hs _ ih =>
      obtain ⟨_,eq,next⟩ := (ih running).advance hs
      cases eq
      exact next live
    | resume _ running hs _ _ _ ih | enter _ running hs _ _ _ _ _ ih =>
      obtain ⟨_,eq,_⟩ := (ih running).advance hs
      cases eq
  intro e vis live op ext
  rw [drop_eq] at ext
  have h := allowed_here (safe vis live).here (by intro eq; rw [eq] at ext; cases ext)
  simp only [allowed,ext] at h
  have h := (Bool.and_eq_true_iff.mp h).1
  unfold localByte at h
  split at h
  · contradiction
  · exact ⟨.inr (Option.isSome_iff_exists.mp h),by intro eq; contradiction⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem Token.scan_ok : scan Verified.code 0 = true := by decide +kernel

theorem Token.supported {msg : Msg} {t : TransactionState} {u : Substate} {g : Nat}
    (code : Verified.code = bytes msg.code) (env : Env cd (start msg t u g))
    (world : World msg.currentTarget s t u) (result : Frame) :
    Supported (start msg t u g) result :=
  supported_of_scan env world (code ▸ scan_ok) result

end Osaka.Tx
