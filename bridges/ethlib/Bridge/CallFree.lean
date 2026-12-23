import Bridge.Frame

namespace Osaka
open EthLib.Base EthLib.Execution.Evm Tarn
open EthLib.Execution.State (TransactionState)

variable {fork : Fork} {Meter : Type} [GasMeter Meter] [LawfulGasMeter Meter] [Exact Meter]
  [Late fork] [Metered fork Meter]

/-- Scan instruction boundaries, skipping PUSH data exactly as JUMPDEST does.
    With localOnly set, exclude external code reads as well as calls. -/
def callFree (localOnly : Bool) : List Nat → Nat → Bool
  | [], _ => true
  | _ :: t, k+1 => callFree localOnly t k
  | b :: t, 0 =>
    (match decode (b :: t) with
     | some (i, _) => decide (i ≠ .staticcall) && (!localOnly || decide (i ≠ .extcodecopy))
     | none => b == 0 || b == 254) && callFree localOnly t (width b)

variable {localOnly : Bool} {e f : Evm fork Meter}

private theorem skipped (l : List Nat) (n : Nat) :
    callFree localOnly l n = callFree localOnly (l.drop n) 0 := by
  induction n generalizing l with
  | zero => rfl
  | succ n ih => cases l <;> simp [callFree, ih]

private theorem jump_scan (l : List Nat) (p k d : Nat)
    (ok : callFree localOnly l k = true) (hit : elem d (jumpdests l p k) = true) :
    ∃ n, d = p+n ∧ callFree localOnly (l.drop n) 0 = true := by
  induction l generalizing p k with
  | nil => cases k <;> cases hit
  | cons b t ih =>
    have next (w : Nat) (h : callFree localOnly t w = true)
        (hd : elem d (jumpdests t (p+1) w) = true) :
        ∃ n, d = p+n ∧ callFree localOnly ((b :: t).drop n) 0 = true := by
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

private theorem fall_scan {l : List Nat} {i : Instr} {n : Nat}
    (ok : callFree localOnly l 0 = true) (dec : decode l = some (i,n)) :
    i ≠ .staticcall ∧ (localOnly = true → i ≠ .extcodecopy) ∧
      callFree localOnly (l.drop n) 0 = true := by
  cases l with
  | nil => cases dec
  | cons b t =>
    rw [callFree,dec] at ok
    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq] at ok
    refine ⟨ok.1.1,fun h => ok.1.2.resolve_left (by simp [h]),?_⟩
    have eq : n = width b + 1 := by
      unfold width
      rw [decode] at dec
      split at dec <;> simp only [*, ite_false] <;>
        repeat' first | split at dec | cases dec | rfl
    rw [eq,List.drop_succ_cons,← skipped]
    exact ok.2

set_option maxHeartbeats 2000000 in
private theorem pc_next {cd : Call} {l : List Nat} {i : Instr} {n : Nat} {m a : Machine}
    (no : i ≠ .staticcall) (h : execI cd l i n m = .next a) :
    a.pc = n ∨ isDest l a.pc = true := by
  cases i <;> try contradiction
  all_goals
    rw [execI] at h
    repeat' split at h
  all_goals cases h <;> first | exact Or.inl rfl | exact Or.inr (by assumption)

-- Only the current stack head can be read by EXTCODECOPY in this step.
private theorem frame_inputs (e : Evm fork Meter) : ∃ cd : Call, Inputs cd e ∧ Accounts cd e := by
  let addr := toAddressMasked (e.stack.val.headD 0)
  let ext := accountCode (recordAccountRead e addr) addr
  refine ⟨⟨mem e.message.data,e.message.data.size,e.message.value.toNat,
    {hash := fun ns => (keccak ⟨(ns.map UInt8.ofNat).toArray⟩).toNat,
     codeAt := fun _ => match ext with | .ok b => bytes b | .error _ => []}⟩,
     ⟨rfl,rfl,rfl,?_⟩,?_⟩
  · intro b
    have rt : (bytes b).map UInt8.ofNat = b.data.toList := by
      simp [bytes,List.map_map,Function.comp_def]
    simp only [rt]
    exact Nat.mod_eq_of_lt (keccak b).isLt
  · intro v b top read
    have eq : e.stack.val.headD 0 = v := by simp [List.headD_eq_head?_getD,top]
    simp only [ext,addr,eq,read]

private structure Safe (localOnly : Bool) (e : Evm fork Meter) : Prop where
  rel : StateRel (view e) e
  full : callFree localOnly (bytes e.code) 0 = true
  here : callFree localOnly ((bytes e.code).drop e.pc) 0 = true

private theorem Safe.advance {r : StepResult fork Meter} (h : Safe localOnly e)
    (hs : EthLib.Execution.Evm.step fork e = .ok r) :
    ∃ f, r = .next f ∧ (f.running = true → Safe localOnly f) := by
  have ok := h.here
  cases dec : decode ((bytes e.code).drop e.pc) with
  | none =>
    suffices stop : EthLib.Execution.Evm.step fork e = (.next <$> stopStep e) by
      rw [stop] at hs
      cases hs
      exact ⟨_,rfl,by intro bad; cases bad⟩
    by_cases hp : e.pc < e.code.size
    · rw [front _ hp] at ok dec
      rw [callFree,dec] at ok
      have tag : e.code[e.pc].toNat = 0 ∨ e.code[e.pc].toNat = 254 := by
        simpa using (Bool.and_eq_true_iff.mp ok).1
      rcases tag with hz | hi
      · have hz' : e.code[e.pc] = 0 := UInt8.toNat_inj.mp hz
        simp only [EthLib.Execution.Evm.step,stepWith,dite_eq_left hp,hz']
        rfl
      · have hi' : e.code[e.pc] = 254 := UInt8.toNat_inj.mp hi
        simp only [EthLib.Execution.Evm.step,stepWith,dite_eq_left hp,hi'] at hs
        cases hs
    · simp only [EthLib.Execution.Evm.step,stepWith,dite_eq_right hp]
      rfl
  | some pair =>
    obtain ⟨i,n⟩ := pair
    obtain ⟨no,_,fall⟩ := fall_scan ok dec
    obtain ⟨cd,env,acc⟩ := frame_inputs e
    rw [← drop_eq] at dec
    cases single_step h.rel env (fun _ => acc) dec hs with
    | call tag => contradiction
    | localStep eq effect =>
      refine ⟨_,eq,?_⟩
      intro live
      generalize hx : execI _ _ _ _ _ = a at effect
      cases effect with
      | done same => exact absurd live (by simp [same.halted])
      | next rel code _ =>
        refine ⟨rel.machine ▸ rel,by rw [code]; exact h.full,?_⟩
        have pcEq := congrArg Machine.pc rel.machine
        simp only [view] at pcEq
        rw [code,← pcEq]
        rcases pc_next no hx with pc | dest
        · rw [pc,← List.drop_drop]
          exact fall
        · obtain ⟨k,hk,safe⟩ := jump_scan _ 0 0 _ h.full dest
          rwa [hk,Nat.zero_add]

private theorem safe_visit {msg : Message fork} {s : TransactionState} {u : Substate} {g : Nat}
    {result z : Evm fork Meter} (ok : callFree localOnly (bytes msg.code) 0 = true)
    (vis : Visit (start (Meter := Meter) msg s u g) result e z) (live : e.running = true) :
    Safe localOnly e := by
  induction vis with
  | start =>
    have rel : StateRel fresh (start (Meter := Meter) msg s u g) := start_rel ..
    exact ⟨rel.machine ▸ rel,ok,ok⟩
  | next _ running hs _ ih =>
    obtain ⟨_,eq,next⟩ := (ih running).advance hs
    cases eq
    exact next live
  | resume _ running hs _ _ _ ih | enter _ running _ hs _ _ _ _ _ ih =>
    obtain ⟨_,eq,_⟩ := (ih running).advance hs
    cases eq

variable {msg : Message fork} {s : TransactionState} {u : Substate} {g : Nat} {z : Evm fork Meter}

theorem discipline_of_callFree (ok : callFree localOnly (bytes msg.code) 0 = true) :
    Discipline (start (Meter := Meter) msg s u g) z := by
  intro e f _ vis live ⟨dec,_⟩
  rw [AtCall,drop_eq] at dec
  exact absurd rfl (fall_scan (safe_visit ok vis live).here dec).1

theorem matching_of_callFree {ch : Chain} {mode : Bool}
    (ok : callFree true (bytes msg.code) 0 = true) :
    Matching ch (start (Meter := Meter) msg s u g) z mode := by
  intro e f vis live _
  have here := (safe_visit ok vis live).here
  constructor
  · intro cd _ n dec
    rw [drop_eq] at dec
    exact absurd rfl ((fall_scan here dec).2.1 rfl)
  · intro ⟨dec,_⟩
    rw [AtCall,drop_eq] at dec
    exact absurd rfl (fall_scan here dec).1

end Osaka
