/- Words known to be below 2^160. The machine is stuck at a call of a wider
   address, so a code that does not cut its address needs a reason, and so
   does the length of bytes that a call sends on. The reasons here: a test on
   the way to the call, CALLER or ADDRESS, and the address of a creation. A
   fact ends where a loop or a method starts, and where a word is bound that
   the node may read. A test that bounds a word by a small number is a fact as
   well, so that a loop in the turns of another one has a closer bound. So is one
   that came out true and orders two words: what is known of one of them, then or
   later, bounds the other (`Bounds`). -/
import Tarn.Tx.Loop

namespace Tarn.Tx.DAG
open Kernel

/-- Node `i` is a test. In a list of facts it says that it came out true. -/
def isTest (c : Ctx) (i : Nat) : Bool :=
  match c.node i with
  | some (.op .lt _) | some (.op .iszero _) => true
  | _ => false

/-- Word `p` is below 2^160. A test is a fact of the other kind. -/
def note (c : Ctx) (p : Nat) (fs : List Nat) : List Nat := cond (isTest c p) fs (p::fs)

/-- `x` came out true and is the zero of `y`, which compares a small number
    with a word, or two words. -/
def caps (c : Ctx) (x y : Nat) (fs : List Nat) : List Nat :=
  match c.node y with
  | some (.op .lt [p,q]) => match c.node p,c.node q with
    | some (.num m),_ => cond (Nat.blt m (2^128)) (x::fs) fs
    | _,some (.num _) => fs
    | _,_ => x::fs
  | _ => fs

/-- What a test says that came out not zero, or zero. -/
def learn (c : Ctx) : Nat → Bool → Nat → List Nat → List Nat
  | 0,_,_,fs => fs
  | n+1,yes,x,fs => match c.node x with
    | some (.op .iszero [y]) => cond (Nat.blt y x) (learn c n (!yes) y (cond yes (caps c x y fs) fs)) fs
    | some (.op .and [p,q]) => cond (yes && Nat.blt p x && Nat.blt q x)
        (learn c n true q (learn c n true p fs)) fs
    | some (.op .or [p,q]) => cond (!yes && Nat.blt p x && Nat.blt q x)
        (learn c n false q (learn c n false p fs)) fs
    | some (.op .lt [p,q]) => cond (Nat.blt p x && Nat.blt q x)
        (match yes,c.node p,c.node q with
          | true,_,some (.num m) => cond (Nat.ble m (2^160)) (note c p (cond (Nat.ble m (2^128)) (x::fs) fs)) fs
          | false,some (.num m),_ => cond (Nat.blt m (2^160)) (note c q fs) fs
          | true,some (.num _),_ => fs
          | true,_,_ => x::fs
          | _,_,_ => fs) fs
    | some (.op .eq [p,q]) => cond (yes && Nat.blt p x && Nat.blt q x)
        (match c.node p,c.node q with
          | _,some (.num m) => cond (Nat.blt m (2^160)) (note c p fs) fs
          | some (.num m),_ => cond (Nat.blt m (2^160)) (note c q fs) fs
          | _,_ => fs) fs
    | _ => fs

/-- The first read of any rebound word invalidates facts at and beyond
    that node. Scan the graph once per binding, even in a nested loop. -/
private def firstRead (ids : List Nat) : List (Nat × Nat) → Option Nat
  | [] => none
  | (i,k) :: xs => if elem k ids then some i else firstRead ids xs

def kept (g : Nodes) (ids fs : List Nat) : List Nat :=
  if fs.isEmpty then [] else
  let limit := firstRead ids (words g 0)
  fs.filter fun i => limit.all (Nat.blt i)

private theorem before_read {ids : List Nat} {i : Nat} : ∀ xs,
    (firstRead ids xs).all (Nat.blt i) = true →
    below (fun k => !elem k ids) (i+1) xs = true
  | [],_ => rfl
  | (j,k)::xs,h => by
    rw [below]
    cases lt : Nat.blt j (i+1)
    · rfl
    rw [firstRead] at h
    cases present : elem k ids
    · rw [ite_eq_right (by rw [present]; decide)] at h
      simp only [Bool.cond_true,Bool.not_false,Bool.true_and]
      exact before_read xs h
    · rw [ite_eq_left present] at h
      have := Nat.blt_eq.mp lt
      have := Nat.blt_eq.mp (show Nat.blt i j = true from h)
      omega

/-- Word `j` is an address. -/
def address (c : Ctx) (j : Nat) (fs : List Nat) : List Nat :=
  match c.node j with
  | some (.wvar k) => cond (Nat.beq k j) (j::fs) fs
  | _ => fs

structure Low (g : Nodes) (cd : TxCall) (e : Kernel.Env) (fs : List Nat) : Prop where
  small : ∀ i ∈ fs, value g cd e i < 2^160
  tests : ∀ i ∈ fs, isTest (bare g) i = true → value g cd e i ≠ 0

variable {g : Nodes} {cd : TxCall} {e : Kernel.Env}

theorem Low.nil : Low g cd e [] := ⟨nofun,nofun⟩

theorem Low.cons {i fs} (h : value g cd e i < 2^160) (t : isTest (bare g) i = true → value g cd e i ≠ 0) (l : Low g cd e fs) :
    Low g cd e (i::fs) := by
  refine ⟨fun j m => ?_,fun j m => ?_⟩ <;> rcases List.mem_cons.mp m with rfl | m
  · exact h
  · exact l.small j m
  · exact t
  · exact l.tests j m

theorem Low.note {i fs} (h : value g cd e i < 2^160) (l : Low g cd e fs) : Low g cd e (note (bare g) i fs) := by
  unfold DAG.note
  cases t : isTest (bare g) i
  · exact l.cons h (by rw [t]; nofun)
  · exact l

/-- A test is zero or one. -/
theorem Low.test {i fs} (one : value g cd e i ≤ 1) (h : value g cd e i ≠ 0) (l : Low g cd e fs) : Low g cd e (i::fs) :=
  l.cons (Nat.lt_of_le_of_lt one (by decide)) fun _ => h

theorem Low.caps {x y fs} (one : value g cd e x ≤ 1) (h : value g cd e x ≠ 0) (l : Low g cd e fs) :
    Low g cd e (caps (bare g) x y fs) := by
  unfold DAG.caps
  split
  · split
    · rename_i m _
      cases Nat.blt m (2^128)
      · exact l
      · exact l.test one h
    · exact l
    · exact l.test one h
  · exact l

theorem learn_ok (hc : CtxOk g (bare g)) : ∀ n yes x fs, Low g cd e fs →
    (yes = true ↔ value g cd e x ≠ 0) → Low g cd e (learn (bare g) n yes x fs)
  | 0,_,_,_,l,_ => l
  | n+1,yes,x,fs,l,h => by
    unfold learn
    split
    · rename_i y nd
      cases lt : Nat.blt y x
      · exact l
      have lt := Nat.blt_eq.mp lt
      have den : value g cd e x = if value g cd e y = 0 then 1 else 0 :=
        Kernel.den_op P cd.toCall Kernel.noLoops e g (ctx_node hc nd) (⟨lt,trivial⟩ : allBelow _ [_])
      have one : value g cd e x ≤ 1 := by rw [den]; split <;> decide
      refine learn_ok hc n _ y _ (by
        cases yes
        · exact l
        · exact l.caps one (h.mp rfl)) ?_
      rw [den] at h
      cases yes <;> by_cases z : value g cd e y = 0 <;> simp_all
    · rename_i p q nd
      cases ok : yes && Nat.blt p x && Nat.blt q x
      · exact l
      simp only [Bool.and_eq_true,Nat.blt_eq] at ok
      obtain ⟨⟨rfl,lp⟩,lq⟩ := ok
      have den : value g cd e x = value g cd e p &&& value g cd e q :=
        Kernel.den_op P cd.toCall Kernel.noLoops e g (ctx_node hc nd) (⟨lp,lq,trivial⟩ : allBelow _ [_,_])
      have ne := h.mp rfl
      rw [den] at ne
      refine learn_ok hc n _ q _ (learn_ok hc n _ p fs l ⟨fun _ z => ne ?_,fun _ => rfl⟩) ⟨fun _ z => ne ?_,fun _ => rfl⟩
      · rw [z,Nat.zero_and]
      · rw [z,Nat.and_zero]
    · rename_i p q nd
      cases ok : !yes && Nat.blt p x && Nat.blt q x
      · exact l
      simp only [Bool.and_eq_true,Nat.blt_eq,Bool.not_eq_true'] at ok
      obtain ⟨⟨rfl,lp⟩,lq⟩ := ok
      have den : value g cd e x = value g cd e p ||| value g cd e q :=
        Kernel.den_op P cd.toCall Kernel.noLoops e g (ctx_node hc nd) (⟨lp,lq,trivial⟩ : allBelow _ [_,_])
      have z : value g cd e p ||| value g cd e q = 0 := by
        rw [← den]; exact Decidable.byContradiction fun ne => by simp [ne] at h
      obtain ⟨zp,zq⟩ := Nat.or_eq_zero_iff.mp z
      exact learn_ok hc n _ q _ (learn_ok hc n _ p fs l (by simp [zp])) (by simp [zq])
    · rename_i p q nd
      cases ok : Nat.blt p x && Nat.blt q x
      · exact l
      simp only [Bool.and_eq_true,Nat.blt_eq] at ok
      have den : value g cd e x = if value g cd e p < value g cd e q then 1 else 0 :=
        Kernel.den_op P cd.toCall Kernel.noLoops e g (ctx_node hc nd) (⟨ok.1,ok.2,trivial⟩ : allBelow _ [_,_])
      have one : value g cd e x ≤ 1 := by rw [den]; split <;> decide
      have h0 := h
      rw [den] at h
      dsimp only [cond]
      split
      · rename_i m nq
        cases small : Nat.ble m (2^160)
        · exact l
        have eq : value g cd e q = m := Kernel.den_num _ _ _ _ _ (ctx_node hc nq)
        refine Low.note ?_ (by
          cases Nat.ble m (2^128)
          · exact l
          · exact l.test one (h0.mp rfl))
        have small := Nat.le_of_ble_eq_true small
        have lt := h.mp rfl
        rw [eq] at lt
        split at lt <;> first | contradiction | omega
      · rename_i m np
        cases small : Nat.blt m (2^160)
        · exact l
        have eq : value g cd e p = m := Kernel.den_num _ _ _ _ _ (ctx_node hc np)
        refine l.note ?_
        have small := Nat.blt_eq.mp small
        rw [eq] at h
        split at h <;> first | (simp at h; done) | omega
      · exact l
      · exact l.test one (h0.mp rfl)
      · exact l
    · rename_i p q nd
      cases ok : yes && Nat.blt p x && Nat.blt q x
      · exact l
      simp only [Bool.and_eq_true,Nat.blt_eq] at ok
      obtain ⟨⟨rfl,lp⟩,lq⟩ := ok
      have den : value g cd e x = if value g cd e p = value g cd e q then 1 else 0 :=
        Kernel.den_op P cd.toCall Kernel.noLoops e g (ctx_node hc nd) (⟨lp,lq,trivial⟩ : allBelow _ [_,_])
      have same : value g cd e p = value g cd e q := by
        have ne := h.mp rfl
        rw [den] at ne
        exact Decidable.byContradiction fun no => ne (by simp [no])
      dsimp only [cond]
      split
      · rename_i m nq
        cases small : Nat.blt m (2^160)
        · exact l
        refine l.note ?_
        rw [same,show value g cd e q = m from Kernel.den_num _ _ _ _ _ (ctx_node hc nq)]
        exact Nat.blt_eq.mp small
      · rename_i m np _
        cases small : Nat.blt m (2^160)
        · exact l
        refine l.note ?_
        rw [← same,show value g cd e p = m from Kernel.den_num _ _ _ _ _ (ctx_node hc np)]
        exact Nat.blt_eq.mp small
      · exact l
    · exact l

theorem kept_ok {ids fs a} (l : Low g cd a fs) (s : Same ids a e) : Low g cd e (kept g ids fs) := by
  have same {i} (m : i ∈ kept g ids fs) : i ∈ fs ∧ value g cd e i = value g cd a i := by
    unfold kept at m
    split at m
    · cases m
    obtain ⟨m,early⟩ := List.mem_filter.mp m
    have free := before_read _ early
    rw [below_words (q := avoids ids) (fun nd => by cases nd <;> rfl)] at free
    exact ⟨m,steady free (Nat.lt_succ_self i) s⟩
  exact ⟨fun i m => by rw [(same m).2]; exact l.small i (same m).1,fun i m t => by rw [(same m).2]; exact l.tests i (same m).1 t⟩

theorem address_ok (hc : CtxOk g (bare g)) {j fs} (l : Low g cd e fs) (h : e j < 2^160) :
    Low g cd e (address (bare g) j fs) := by
  unfold address
  split
  · rename_i k nd
    cases eq : Nat.beq k j
    · exact l
    cases Nat.eq_of_beq_eq_true eq
    refine l.cons ?_ (by unfold isTest; rw [nd]; nofun)
    rw [show value g cd e j = e j from Kernel.den_wvar _ _ _ _ _ (ctx_node hc nd)]
    exact h
  · exact l

end Tarn.Tx.DAG
