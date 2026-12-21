/- Routing lemmas independent of canonical encoding. -/
import Tarn.Surface.Dispatch

namespace Tarn.ABI
open Prelude

private theorem single_ok {cd : Call} {m : Method}
    (sel : selector cd = m.selector.toNat) (val : callValue cd = 0)
    (size : 4 + 32 * width m.params ≤ dataSize cd)
    (good : ∀ b ∈ overlaps cd (width m.params) m.params 0, b = 0) :
    single cd m = m.invoke cd := by
  have valid : matchSelector cd m.selector.toNat (width m.params) = 1 := by
    simp only [matchSelector,weq,sel,val,wiszero,wlt,ite_eq_left,ite_eq_right (Nat.not_lt.mpr size)]
    rfl
  have all (l : List Nat) (h : ∀ b ∈ l, b = 0) :
      l.foldl (fun a b => wand a (wiszero b)) 1 = 1 := by
    induction l with
    | nil => rfl
    | cons b l ih =>
      rw [List.foldl_cons,h b (by simp),show wand 1 (wiszero 0) = 1 from rfl]
      exact ih fun x hx => h x (by simp [hx])
  simp [single,valid,all _ good]

private theorem arm_ok {α : Type} {cd : Call} {m : MethodOf α} (n : Nat)
    (size : 4 + 32 * width m.params ≤ dataSize cd)
    (good : ∀ b ∈ overlaps cd (width m.params) m.params 0, b = 0) :
    arm cd n m = m.invoke cd := by
  have all (l : List Nat) (h : ∀ b ∈ l, b = 0) : l.foldl wor 0 = 0 := by
    induction l with
    | nil => rfl
    | cons b l ih =>
      rw [List.foldl_cons,h b (by simp),show wor 0 0 = 0 from rfl]
      exact ih fun x hx => h x (by simp [hx])
  unfold arm
  dsimp only
  generalize hx : overlaps .. ++ _ = l
  have zero : ∀ b ∈ l, b = 0 := by
    rw [← hx]
    intro b hb
    rcases List.mem_append.mp hb with h|h
    · exact good b h
    · split at h <;> simp [wlt,Nat.not_lt.mpr size] at h
      exact h
  cases l with
  | nil => rfl
  | cons x l =>
    simp only [List.forall_mem_cons] at zero
    simp [zero.1,all _ zero.2]

private theorem select_ok {α : Type} {ms : List (MethodOf α)} {cd : Call} {m : MethodOf α}
    (hit : MethodOf α → May α) (miss : May α)
    (distinct : Distinct ms) (mem : m ∈ ms) (sel : selector cd = m.selector.toNat) :
    selectMethod cd hit miss ms = hit m := by
  induction ms with
  | nil => cases mem
  | cons a ms ih =>
    have h := List.pairwise_cons.mp distinct
    rw [selectMethod,sel]
    rcases List.mem_cons.mp mem with rfl|mem
    · simp [weq]
    · have ne : m.selector.toNat ≠ a.selector.toNat :=
        fun e => h.1 m mem (BitVec.eq_of_toNat_eq e.symm)
      simp [weq,ne,ih h.2 mem]

theorem paid_hit {α : Type} {ms : List (MethodOf α)} {cd : Call} {m : MethodOf α}
    (fallback : May α) (distinct : Distinct ms) (mem : m ∈ ms)
    (sel : selector cd = m.selector.toNat) (pay : m.payable = true ∨ callValue cd = 0)
    (size : 4 + 32 * width m.params ≤ dataSize cd)
    (good : ∀ b ∈ overlaps cd (width m.params) m.params 0, b = 0) :
    dispatch ms cd (.perMethod fallback) = m.invoke cd := by
  have enough : 4 ≤ dataSize cd := Nat.le_trans (Nat.le_add_right ..) size
  simp only [dispatch,ite_eq_left enough,select_ok _ _ distinct mem sel,paidArm]
  rw [arm_ok _ size good]
  rcases pay with h|h
  · rw [h]; rfl
  · rw [h, show (0 == 0 : Bool) = true by rfl, Bool.or_true]; rfl

private theorem minimum_le (ms : List Method) (n : Nat) {m : Method}
    (h : m ∈ ms ∨ n ≤ width m.params) :
    (ms.map (width ·.params)).foldl min n ≤ width m.params := by
  induction ms generalizing n with
  | nil => simpa using h
  | cons a ms ih =>
    simp only [List.map_cons,List.foldl_cons]
    apply ih
    rcases h with h|h
    · rcases List.mem_cons.mp h with rfl|h
      · exact .inr (Nat.min_le_right ..)
      exact .inl h
    exact .inr (Nat.le_trans (Nat.min_le_left ..) h)

theorem dispatch_hit {ms : List Method} {cd : Call} {m : Method}
    (distinct : Distinct ms) (mem : m ∈ ms) (sel : selector cd = m.selector.toNat)
    (val : callValue cd = 0) (size : 4 + 32 * width m.params ≤ dataSize cd)
    (good : ∀ b ∈ overlaps cd (width m.params) m.params 0, b = 0) :
    dispatch ms cd = m.invoke cd := by
  match ms with
  | [] => cases mem
  | [a] =>
    obtain rfl := List.mem_singleton.mp mem
    exact single_ok sel val size good
  | a :: b :: ms =>
    have h := minimum_le (b :: ms) (width a.params) (m := m)
      (by rcases List.mem_cons.mp mem with rfl|h; exact .inr (Nat.le_refl _); exact .inl h)
    let n := ((b :: ms).map (width ·.params)).foldl min (width a.params)
    have hs : 4 + 32*n ≤ dataSize cd := by unfold n; omega
    have ht : 4 ≤ dataSize cd := by omega
    rw [dispatch,closed]
    change (if n = 0 then _ else _) = _
    unfold n at hs
    simp only [val,wlt,ite_eq_right (Nat.not_lt.mpr hs),ite_eq_right (Nat.not_lt.mpr ht),
      dispatchList,select_ok _ _ distinct mem sel,arm_ok _ size good]
    split <;> rfl

private theorem param_cases (cd w i p) :
    (∃ err, ∀ {β : Type} (k : AbiParam.Value p → May β), readParam cd w i p k = .error err) ∨
    ∃ x, ∀ {β : Type} (k : AbiParam.Value p → May β), readParam cd w i p k = k x := by
  cases p
  case tuple ts n d => cases d <;> simp only [readParam] <;> cases abiPointer cd 4 i w
    <;> first | exact .inl ⟨_, fun {_} k => rfl⟩ | exact .inr ⟨_, fun {_} k => rfl⟩
  all_goals simp only [readParam]
  case int bits =>
    by_cases h : bits < 256 <;> simp only [h,ite_true,ite_false]
      <;> cases checkedSigned (cd (wadd 4 (wmul i 32))) bits
      <;> first | exact .inl ⟨_, fun {_} k => rfl⟩ | exact .inr ⟨_, fun {_} k => rfl⟩
  case tail e l => cases readTail cd w i e.isNone l
    <;> first | exact .inl ⟨_, fun {_} k => rfl⟩ | exact .inr ⟨_, fun {_} k => rfl⟩
  case address => cases checkedAddress (argWord cd i)
    <;> first | exact .inl ⟨_, fun {_} k => rfl⟩ | exact .inr ⟨_, fun {_} k => rfl⟩
  case bool => cases checkedBool (argWord cd i)
    <;> first | exact .inl ⟨_, fun {_} k => rfl⟩ | exact .inr ⟨_, fun {_} k => rfl⟩
  case field p _ => cases checkedWord (argWord cd i) p
    <;> first | exact .inl ⟨_, fun {_} k => rfl⟩ | exact .inr ⟨_, fun {_} k => rfl⟩
  all_goals exact .inr ⟨_, fun {_} k => rfl⟩

private theorem reads_sound {cd w ps i k} {out : List Nat}
    (h : readParams cd w ps i k = .ok out) :
    ∃ xs, Decodes cd w ps i xs ∧ k xs = .ok out := by
  induction ps generalizing i with
  | nil => exact ⟨(),.nil i,h⟩
  | cons p ps ih =>
    rw [readParams] at h
    rcases param_cases cd w i p with ⟨_,e⟩|⟨x,e⟩
    · rw [e] at h; contradiction
    rw [e] at h
    obtain ⟨xs,dec,ok⟩ := ih h
    exact ⟨(x,xs),.cons e dec,ok⟩

private theorem checks_zero {bs : List Nat} {a : Nat} (h : bs.foldl wor a = 0) :
    a = 0 ∧ ∀ b ∈ bs, b = 0 := by
  induction bs generalizing a with
  | nil => exact ⟨h,by simp⟩
  | cons b bs ih =>
    obtain ⟨ab,rest⟩ := ih (a := wor a b) h
    obtain ⟨ha,hb⟩ := Nat.or_eq_zero_iff.mp ab
    exact ⟨ha,List.forall_mem_cons.mpr ⟨hb,rest⟩⟩

private theorem arm_sound {cd n m} {out : List Nat} (small : 4 + 32*n ≤ dataSize cd)
    (h : arm cd n m = .ok out) :
    4 + 32 * width m.params ≤ dataSize cd ∧ m.invoke cd = .ok out := by
  unfold arm at h
  dsimp only at h
  generalize eq : overlaps .. ++ _ = checks at h
  have ok : (∀ b ∈ checks, b = 0) ∧ m.invoke cd = .ok out := by
    cases checks with
    | nil => exact ⟨by simp,h⟩
    | cons b bs =>
      simp only at h
      split at h
      · contradiction
      rename_i passed
      exact ⟨List.forall_mem_cons.mpr (checks_zero (Decidable.not_not.mp passed)),h⟩
  refine ⟨?_,ok.2⟩
  by_cases same : width m.params = n
  · rwa [same]
  have bound := ok.1 (wlt (dataSize cd) (4 + 32 * width m.params))
    (by rw [← eq]; simp [same])
  simpa [wlt] using bound

private theorem list_sound {cd n ms out} (val : callValue cd = 0)
    (size : 4 + 32*n ≤ dataSize cd) (h : dispatchList cd n ms = .ok out) :
    ∃ m ∈ ms, Via cd m out := by
  induction ms with
  | nil => cases h
  | cons m ms ih =>
    change selectMethod cd (arm cd n) (.error []) (_ :: _) = _ at h
    rw [selectMethod] at h
    split at h
    · rename_i sel
      obtain ⟨bound,invoke⟩ := arm_sound size h
      exact ⟨m,by simp,by simpa [weq] using sel,val,bound,reads_sound invoke⟩
    obtain ⟨m',mem,via⟩ := ih h
    exact ⟨m',List.mem_cons_of_mem _ mem,via⟩

private theorem guard_sound {cd : Call} {k : Nat}
    (h : wand (wiszero (callValue cd)) (wiszero (wlt (dataSize cd) k)) ≠ 0) :
    callValue cd = 0 ∧ k ≤ dataSize cd := by
  by_cases val : callValue cd = 0
  · refine ⟨val,Nat.le_of_not_lt fun short => h ?_⟩
    rw [val,wlt,ite_eq_left short]
    rfl
  rw [wiszero,ite_eq_right val,show ∀ n, wand 0 n = 0 from Nat.zero_and] at h
  contradiction

theorem dispatch_sound {cd ms out} (h : dispatch ms cd = .ok out) :
    ∃ m ∈ ms, Via cd m out := by
  match ms with
  | [] => cases h
  | [m] =>
    rw [dispatch,closed,single] at h
    split at h
    · rename_i flag
      have zero (l : List Nat) : l.foldl (fun a b => wand a (wiszero b)) 0 = 0 := by
        induction l with
        | nil => rfl
        | cons b l ih => rw [List.foldl_cons,show wand 0 _ = 0 from Nat.zero_and _, ih]
      unfold matchSelector weq at flag
      split at flag
      · rename_i sel
        have guards := guard_sound (cd := cd) (k := 4 + 32 * width m.params) (by
          intro bad
          apply flag
          rw [bad,show wand 1 0 = 0 from rfl,zero])
        exact ⟨m,by simp,sel,guards.1,guards.2,reads_sound h⟩
      rw [show ∀ n, wand 0 n = 0 from fun _ => Nat.zero_and _,zero] at flag
      contradiction
    contradiction
  | a :: b :: ms =>
    rw [dispatch,closed] at h
    split at h
    · rename_i empty
      split at h
      · rename_i passed
        obtain ⟨val,size⟩ := guard_sound passed
        exact list_sound val (by rw [empty]; simpa using size) h
      contradiction
    split at h
    · contradiction
    rename_i passed
    obtain ⟨val,size⟩ := Nat.or_eq_zero_iff.mp (Decidable.not_not.mp passed)
    exact list_sound val (by simpa [wlt] using size) h

end Tarn.ABI
