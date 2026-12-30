/- Two paths that meet: the source form and its link to `Flow.branch`. What
   follows the join is read and linked once, for any words that the arms can
   leave. How often a source would repeat it instead is `Joining`'s to
   say. -/
import Tarn.Tx.Turns

namespace Tarn.Tx
open Surface

namespace DAG
open Kernel

/-- Words from `lo` on and before `hi` are `f`'s, as words from `mid` on. -/
def over (e : Kernel.Env) (f : Nat → Nat) (lo mid hi : Nat) : Kernel.Env :=
  {e with word := fun j => match Nat.ble lo j && Nat.blt j hi with
    | true => (match Nat.ble mid j with | true => f j % W | false => f j)
    | false => e.word j}

/-- The same words are all that an open buffer binds. -/
def Grow.lands (lo hi : Nat) : Grow → Bool
  | .done _ | .relay _ => true
  | .read _ j p | .look _ j p | .said _ j p | .peek _ _ _ _ j p => inside j && p.lands lo hi
  | .require _ _ p | .write _ _ _ p | .put _ _ p | .poke _ _ _ _ _ p | .under _ _ p | .bytes _ _ _ _ p | .raw _ _ _ p | .part _ _ _ _ p
  | .reply _ _ _ _ p => p.lands lo hi
  | .fork _ a b => a.lands lo hi && b.lands lo hi
  | .loop h _ _ _ rest => h.ids.all inside && rest.lands lo hi
  | .built _ _ _ b _ o p => b.lands lo hi && o.binds.all inside && p.lands lo hi
  | .take _ _ o p => o.binds.all inside && p.lands lo hi
  | .clear _ p => p.lands lo hi
  | .next _ _ | .leave _ _ => false
where
  inside (j : Nat) := Nat.ble lo j && Nat.blt j hi

/-- Every way on ends by naming all of `js`, and binds only words from `lo`
    on and before `hi`. `got` are the words named right before. -/
def Flow.lands (lo hi : Nat) (js : List Nat) : Flow → List Nat → Bool
  | .pass, got => js.all (got.contains ·)
  | .alias _ j p, got => inside j && p.lands lo hi js (j::got)
  | .read _ j p, _ | .arg _ j p, _ | .closed _ _ j p, _ | .ask _ _ j p, _ | .look _ j p, _ | .reply _ j p, _
  | .create _ _ _ j p, _ => inside j && p.lands lo hi js []
  | .code _ _ ids p, _ => ids.all inside && p.lands lo hi js []
  | .write _ _ _ p, _ | .log _ _ p, _ | .require _ _ p, _ | .method p, _ => p.lands lo hi js []
  | .branch _ a b p, _ => a.lands lo hi [] [] && b.lands lo hi [] [] && p.lands lo hi js []
  | .choose _ a b, _ => a.lands lo hi js [] && b.lands lo hi js []
  | .loop h _ rest, _ => h.ids.all inside && rest.lands lo hi js []
  | .built _ _ b _ o p, _ => b.lands lo hi && o.binds.all inside && (match o with | .ret | .revert => true | _ => p.lands lo hi js [])
  | .next _ _, _ => false
  | .revert _, _ | .buffer _ _, _ | .finish _, _ | .deploy _, _ | .destroys _, _ | .relay _, _ => true
where
  inside (j : Nat) := Nat.ble lo j && Nat.blt j hi

section
variable {lo hi : Nat} {z : Kernel.Env → Prop} (step : ∀ e j a, Flow.lands.inside lo hi j = true → z e → z (bindWord e j a))
include step

private theorem lands_assign : ∀ ids xs e, ids.all (Flow.lands.inside lo hi) = true → z e → z (assign e ids xs)
  | [], _, _, _, h => h
  | _::_, [], _, _, h => h
  | j::js, _::xs, _, ok, h => by
    simp only [List.all_cons,Bool.and_eq_true] at ok
    exact lands_assign js xs _ ok.2 (step _ j _ ok.1 h)

private theorem lands_carry : ∀ ids xs e, ids.all (Flow.lands.inside lo hi) = true → z e → z (carry e ids xs)
  | [], _, _, _, h => h
  | j::js, xs, _, ok, h => by
    simp only [List.all_cons,Bool.and_eq_true] at ok
    exact lands_carry js xs.tail _ ok.2 (step _ j _ ok.1 h)

private theorem out_lands (v cd) (ex : Extra) (bs : Kernel.Env → List Nat) {o : Out} {k k' : List Nat → Tail} {e s} (he : z e)
    (h : o.binds.all (Flow.lands.inside lo hi) = true) (hk : ∀ d e s, (match o with | .ret | .revert => false | _ => true) = true → z e → k d e s = k' d e s) :
    o.eval v cd ex bs k e s = o.eval v cd ex bs k' e s := by
  cases o with
  | ret | revert => rfl
  | log ts =>
    simp only [Out.eval]
    split
    · rfl
    · exact hk _ _ _ rfl he
  | hash j => exact hk _ _ _ rfl (step _ _ _ (by simpa [Out.binds] using h) he)
  | ask q j =>
    simp only [Out.eval]
    congr 1
    funext d x s
    exact hk _ _ _ rfl (step _ _ _ (by simpa [Out.binds] using h) he)
  | close => exact hk _ _ _ rfl he

private theorem grow_lands (v cd) (ex : Extra) (o : Tail) (full : ∀ e a, z e → z (refill e a)) : ∀ (p : Grow) (k k' : Tail) (e s),
    p.lands lo hi = true → z e → (∀ e s, z e → k e s = k' e s) → p.run v cd ex o k e s = p.run v cd ex o k' e s
  | .done _,_,_,e,s,_,he,hk => hk e s he
  | .read _ _ p,k,k',e,s,h,he,hk | .peek _ _ _ _ _ p,k,k',e,s,h,he,hk => by
    simp only [Grow.lands,Bool.and_eq_true] at h
    exact grow_lands v cd ex o full p k k' _ s h.2 (step _ _ _ h.1 he) hk
  | .look _ _ p,k,k',e,s,h,he,hk => by
    simp only [Grow.lands,Bool.and_eq_true] at h
    simp only [Grow.run]
    congr 1
    funext n
    exact grow_lands v cd ex o full p k k' _ s h.2 (step _ _ _ h.1 he) hk
  | .said _ _ p,k,k',e,s,h,he,hk => by
    simp only [Grow.lands,Bool.and_eq_true] at h
    simp only [Grow.run]
    split
    · exact grow_lands v cd ex o full p k k' _ s h.2 (step _ _ _ h.1 he) hk
    · rfl
  | .write _ _ _ p,k,k',e,s,h,he,hk => by
    simp only [Grow.run]
    split
    · rfl
    · exact grow_lands v cd ex o full p k k' e _ h he hk
  | .require _ _ p,k,k',e,s,h,he,hk => by
    simp only [Grow.run]
    split
    · rfl
    · exact grow_lands v cd ex o full p k k' e s h he hk
  | .fork _ a b,k,k',e,s,h,he,hk => by
    simp only [Grow.lands,Bool.and_eq_true] at h
    simp only [Grow.run]
    split
    · exact grow_lands v cd ex o full b k k' e s h.2 he hk
    · exact grow_lands v cd ex o full a k k' e s h.1 he hk
  | .put _ _ p,k,k',e,s,h,he,hk | .poke _ _ _ _ _ p,k,k',e,s,h,he,hk | .under _ _ p,k,k',e,s,h,he,hk | .bytes _ _ _ _ p,k,k',e,s,h,he,hk | .raw _ _ _ p,k,k',e,s,h,he,hk
  | .part _ _ _ _ p,k,k',e,s,h,he,hk =>
    grow_lands v cd ex o full p k k' _ s h (full _ _ he) hk
  | .reply _ _ _ _ p,k,k',e,s,h,he,hk => by
    simp only [Grow.run]
    split
    · exact grow_lands v cd ex o full p k k' _ s h (full _ _ he) hk
    · rfl
  | .loop l _ _ a p,k,k',e,s,h,he,hk => by
    simp only [Grow.lands,Head.ids,List.all_cons,Bool.and_eq_true] at h
    have last (m ys a) : p.run v cd ex o k (refill (l.env e m ys) a) = p.run v cd ex o k' (refill (l.env e m ys) a) := funext fun s =>
      grow_lands v cd ex o full p k k' _ s h.2 (full _ _ (lands_carry step l.js ys _ h.1.2 (step _ _ _ h.1.1 he))) hk
    simp only [Grow.run,Head.evalB,last]
  | .built _ _ _ b f o' p,k,k',e,s,h,he,hk => by
    simp only [Grow.lands,Bool.and_eq_true] at h
    simp only [Grow.run]
    exact grow_lands v cd ex _ full b _ _ _ s h.1.1 (full _ _ he) fun a s ha => out_lands step v cd ex _ ha h.1.2 fun d a s _ ha =>
      grow_lands v cd {ex with ret := d} o full p k k' _ s h.2 (full _ _ ha) hk
  | .take f _ o' p,k,k',e,s,h,he,hk => by
    simp only [Grow.lands,Bool.and_eq_true] at h
    simp only [Grow.run]
    exact out_lands step v cd ex _ he h.1 fun d a s _ ha => grow_lands v cd {ex with ret := d} o full p k k' _ s h.2 ha hk
  | .clear _ p,k,k',e,s,h,he,hk => grow_lands v cd ex o full p k k' _ s h (full _ _ he) hk
  | .relay _,_,_,_,_,_,_,_ => rfl
  | .next _ _,_,_,_,_,h,_,_ | .leave _ _,_,_,_,_,h,_,_ => by cases h

/-- Two ways to go on that agree wherever `p` can lead are the same after it. -/
theorem lands_eval (v cd) : ∀ (p : Flow) (ex : Extra) (js got : List Nat) (k k' : Tail) (e s), p.lands lo hi js got = true → z e →
    (∀ j ∈ got, e.word j < W) → (∀ e s, z e → (∀ j ∈ js, e.word j < W) → k e s = k' e s) →
    p.eval v cd ex k e s = p.eval v cd ex k' e s
  | .pass,ex,js,got,k,k',e,s,h,he,hg,hk => by
    simp only [Flow.lands,List.all_eq_true,List.contains_iff_mem] at h
    exact hk e s he fun j hj => hg j (h j hj)
  | .alias y j p,ex,js,got,k,k',e,s,h,he,hg,hk => by
    simp only [Flow.lands,Bool.and_eq_true] at h
    refine lands_eval v cd p ex js (j::got) k k' _ s h.2 (step _ _ _ h.1 he) (fun i hi => ?_) hk
    simp only [bindWord_eq,put]
    split
    · exact Nat.mod_lt _ (by decide)
    · exact hg i ((List.mem_cons.mp hi).resolve_left ‹_›)
  | .read q j p,ex,js,_,k,k',e,s,h,he,_,hk | .arg q j p,ex,js,_,k,k',e,s,h,he,_,hk => by
    simp only [Flow.lands,Bool.and_eq_true] at h
    exact lands_eval v cd p ex js [] k k' _ s h.2 (step _ _ _ h.1 he) nofun hk
  | .closed pc xs j p,ex,js,_,k,k',e,s,h,he,_,hk => by
    simp only [Flow.lands,Bool.and_eq_true] at h
    simp only [Flow.eval]
    congr 1
    funext d a
    exact lands_eval v cd p _ js [] k k' _ s h.2 (step _ _ _ h.1 he) nofun hk
  | .ask q x j p,ex,js,_,k,k',e,s,h,he,_,hk | .create q t x j p,ex,js,_,k,k',e,s,h,he,_,hk => by
    simp only [Flow.lands,Bool.and_eq_true] at h
    simp only [Flow.eval]
    congr 1
    funext d a s
    exact lands_eval v cd p _ js [] k k' _ s h.2 (step _ _ _ h.1 he) nofun hk
  | .look q j p,ex,js,_,k,k',e,s,h,he,_,hk => by
    simp only [Flow.lands,Bool.and_eq_true] at h
    simp only [Flow.eval]
    congr 1
    funext n
    exact lands_eval v cd p ex js [] k k' _ s h.2 (step _ _ _ h.1 he) nofun hk
  | .code a off ids p,ex,js,_,k,k',e,s,h,he,_,hk => by
    simp only [Flow.lands,Bool.and_eq_true] at h
    simp only [Flow.eval]
    congr 1
    funext bs
    exact lands_eval v cd p ex js [] k k' _ s h.2 (lands_assign step ids _ _ h.1 he) nofun hk
  | .reply off j p,ex,js,_,k,k',e,s,h,he,_,hk => by
    simp only [Flow.lands,Bool.and_eq_true] at h
    simp only [Flow.eval]
    split
    · exact lands_eval v cd p ex js [] k k' _ s h.2 (step _ _ _ h.1 he) nofun hk
    · rfl
  | .write _ _ _ p,ex,js,_,k,k',e,s,h,he,_,hk | .log _ _ p,ex,js,_,k,k',e,s,h,he,_,hk => by
    simp only [Flow.eval]
    split
    · rfl
    · exact lands_eval v cd p ex js [] k k' _ _ h he nofun hk
  | .require _ _ p,ex,js,_,k,k',e,s,h,he,_,hk => by
    simp only [Flow.eval]
    split
    · rfl
    · exact lands_eval v cd p ex js [] k k' _ _ h he nofun hk
  | .method p,ex,js,_,k,k',e,s,h,he,_,hk => lands_eval v cd p ex js [] k k' e s h he nofun hk
  | .branch i a b p,ex,js,_,k,k',e,s,h,he,_,hk => by
    simp only [Flow.lands,Bool.and_eq_true] at h
    have next (e s) (he : z e) (_ : ∀ j ∈ ([] : List Nat), e.word j < W) := lands_eval v cd p ex js [] k k' e s h.2 he nofun hk
    simp only [Flow.eval]
    split
    · exact lands_eval v cd b ex [] [] _ _ e s h.1.2 he nofun next
    · exact lands_eval v cd a ex [] [] _ _ e s h.1.1 he nofun next
  | .choose i a b,ex,js,_,k,k',e,s,h,he,_,hk => by
    simp only [Flow.lands,Bool.and_eq_true] at h
    simp only [Flow.eval]
    split
    · exact lands_eval v cd b ex js [] k k' e s h.2 he nofun hk
    · exact lands_eval v cd a ex js [] k k' e s h.1 he nofun hk
  | .loop l body rest,ex,js,_,k,k',e,s,h,he,_,hk => by
    simp only [Flow.lands,Bool.and_eq_true] at h
    simp only [Flow.eval,Head.eval]
    suffices ∀ n r xs s, iterate (fun m ys K => body.eval v cd ex (l.back (fun ys => rest.eval v cd ex k (l.env e m ys)) K) (l.env e m ys))
        (fun ys => rest.eval v cd ex k (l.env e (v e l.count) ys)) n r xs s =
      iterate (fun m ys K => body.eval v cd ex (l.back (fun ys => rest.eval v cd ex k' (l.env e m ys)) K) (l.env e m ys))
        (fun ys => rest.eval v cd ex k' (l.env e (v e l.count) ys)) n r xs s from this _ _ _ s
    intro n r
    simp only [Head.ids,List.all_cons,Bool.and_eq_true] at h
    have last (m xs s) := lands_eval v cd rest ex js [] k k' _ s h.2 (lands_carry step l.js xs _ h.1.2 (step _ l.i m h.1.1 he)) nofun hk
    induction r with
    | zero => intro xs s; exact last _ xs s
    | succ r ih =>
      intro xs s
      simp only [iterate]
      exact congrArg (fun k => body.eval v cd ex k _ s) (funext fun _ => funext fun s =>
        Head.back_same rfl rfl (fun _ ys => last _ ys s) (fun ys => ih ys s))
  | .built base start b l o p,ex,js,_,k,k',e,s,h,he,_,hk => by
    simp only [Flow.lands,Bool.and_eq_true] at h
    simp only [Flow.eval]
    -- The bytes come and go, so the ghost of `e` is put back before `z`.
    refine grow_lands (z := fun a => z (refill a e.arr)) (fun a j x hj ha => step _ j x hj ha) v cd ex _ (fun _ _ ha => ha)
      b _ _ _ s h.1.1 he fun a s ha => ?_
    refine out_lands (z := fun a => z (refill a e.arr)) (fun a j x hj ha => step _ j x hj ha) v cd ex _ ha h.1.2 fun d a s go ha => ?_
    exact lands_eval v cd p {ex with ret := d} js [] k k' (refill a e.arr) s (by cases o <;> first | exact h.2 | cases go) ha nofun hk
  | .revert _,_,_,_,_,_,_,_,_,_,_,_ | .buffer _ _,_,_,_,_,_,_,_,_,_,_,_ | .finish _,_,_,_,_,_,_,_,_,_,_,_
  | .deploy _,_,_,_,_,_,_,_,_,_,_,_ | .destroys _,_,_,_,_,_,_,_,_,_,_,_ | .relay _,_,_,_,_,_,_,_,_,_,_,_ => rfl
end

/-- What follows a join runs from the words of `over`, whichever arm led there. -/
theorem branched {v cd} {ex : Extra} {i a b p k e s} {r : List Nat → Own → Run} {lo mid n : Nat}
    (la : a.lands lo (mid+n) (List.range' mid n) [] = true) (lb : b.lands lo (mid+n) (List.range' mid n) [] = true)
    (hr : ∀ f s, r ((List.range' mid n).map f) s = p.eval v cd ex k (over e f lo mid (mid+n)) s) :
    Flow.eval v cd ex (.branch i a b .pass) (fun e' => r ((List.range' mid n).map e'.word)) e s =
      Flow.eval v cd ex (.branch i a b p) k e s := by
  let z (e' : Kernel.Env) := ∃ f, e' = {e with word := f} ∧ ∀ j, Flow.lands.inside lo (mid+n) j = false → f j = e.word j
  have step (e' j a) (hj : Flow.lands.inside lo (mid+n) j = true) (h : z e') : z (bindWord e' j a) := by
    obtain ⟨f,rfl,hf⟩ := h
    refine ⟨put f j a,bindWord_eq _ _ _,fun i hi => ?_⟩
    unfold put
    split
    · subst i; rw [hj] at hi; cases hi
    · exact hf i hi
  have land (e' s) (h : z e') (hj : ∀ j ∈ List.range' mid n, e'.word j < W) :
      r ((List.range' mid n).map e'.word) s = p.eval v cd ex k e' s := by
    rw [hr e'.word s]
    congr 1
    obtain ⟨f,rfl,hf⟩ := h
    unfold over
    congr
    funext j
    split
    · rename_i ok
      split
      · rename_i above
        simp only [Bool.and_eq_true] at ok
        exact Nat.mod_eq_of_lt (hj j (List.mem_range'_1.mpr ⟨Nat.ble_eq.mp above,Nat.blt_eq.mp ok.2⟩))
      · rfl
    · exact (hf j ‹_›).symm
  simp only [Flow.eval]
  split
  · exact lands_eval step v cd b ex _ [] _ _ e s lb ⟨e.word,rfl,fun _ _ => rfl⟩ nofun land
  · exact lands_eval step v cd a ex _ [] _ _ e s la ⟨e.word,rfl,fun _ _ => rfl⟩ nofun land

/-- The end of an arm: `ys` are the words of the join, from `mid` on. -/
def Flow.ending : List Nat → Nat → Flow
  | [], _ => .pass
  | y::ys, j => .alias y j (ending ys (j+1))

/-- The words that such an end names are `as`. -/
def Ends (v : Kernel.Env → Nat → Nat) : Kernel.Env → List Nat → Nat → List Nat → Prop
  | _, [], _, [] => True
  | e, y::ys, j, a::as => v e y = a ∧ Ends v (bindWord e j (v e y % W)) ys (j+1) as
  | _, _, _, _ => False

private theorem ending_eval {v cd ex k s} : ∀ {ys : List Nat} {as mid e}, Ends v e ys mid as →
    ∃ e', Flow.eval v cd ex (Flow.ending ys mid) k e s = k e' s ∧ (∀ j, j < mid → e'.word j = e.word j) ∧
      (List.range' mid ys.length).map e'.word = as.map (· % W)
  | [], [], _, e, _ => ⟨e,rfl,fun _ _ => rfl,rfl⟩
  | [], _::_, _, _, h | _::_, [], _, _, h => h.elim
  | y::ys, a::as, mid, e, ⟨h,hs⟩ => by
    obtain ⟨e',run,low,all⟩ := ending_eval (k := k) (s := s) (cd := cd) (ex := ex) hs
    refine ⟨e',run,fun j hj => ?_,?_⟩
    · rw [low j (by omega),bindWord_eq]
      exact ite_eq_right (by omega)
    · rw [List.length_cons,List.range'_succ,List.map_cons,all,low mid (by omega),bindWord_eq,← h]
      simp [put]

/-- What an arm leaves, for a `k` that asks no more than the words of the
    join. `k` is a variable where the arms are checked: with what really
    follows in its place, the kernel computes the words, and a signed one
    counts down from 2^256. -/
theorem ended {v cd ex} {k : Tail} {ys as mid e s} {r : Run} (h : Ends v e ys mid as)
    (hk : ∀ e', (List.range' mid ys.length).map e'.word = as.map (· % W) → r = k e' s) :
    r = Flow.eval v cd ex (Flow.ending ys mid) k e s := by
  obtain ⟨e',run,_,all⟩ := ending_eval (cd := cd) (ex := ex) (k := k) (s := s) h
  rw [run,hk e' all]

end DAG

namespace Link
variable {σ : Type}

/-- Two paths that meet: what follows them is `k`, and they lead there by the
    argument of `b`. -/
def joined {α : Type} (k : σ → α) (b : (σ → α) → α) : α := b k

/-- `arms` leads to `rest` by one name for it, whatever that stands for. -/
theorem met [Carried σ] (cd : TxCall) (s : Own)
    (rest : σ → Entry) (arms : (σ → Entry) → Entry) {v} {ex : Extra} {i a b p k e} {lo mid n : Nat}
    (la : a.lands lo (mid+n) (List.range' mid n) [] = true) (lb : b.lands lo (mid+n) (List.range' mid n) [] = true)
    (hb : ∀ (j : σ → Entry) (k : DAG.Tail),
      (∀ x s e', (List.range' mid n).map e'.word = (Carried.words x).map (· % W) → j x cd s = k e' s) →
      arms j cd s = DAG.Flow.eval v cd ex (.branch i a b .pass) k e s)
    (hr : ∀ f s, rest (Carried.make ((List.range' mid n).map f)) cd s =
      p.eval v cd ex k (DAG.over e f lo mid (mid+n)) s) :
    joined rest arms cd s = DAG.Flow.eval v cd ex (.branch i a b p) k e s := by
  unfold joined
  rw [hb rest (fun e' => rest (Carried.make ((List.range' mid n).map e'.word)) cd) fun x s e' h => by rw [h,Carried.small,Carried.law]]
  exact DAG.branched (r := fun ys => rest (Carried.make ys) cd) la lb hr
/-! ### Making one

`k` goes into both arms of what is before it, as a name. -/

theorem shared {α : Type} (x : Tx σ) (k : σ → Tx α) (b : (σ → Tx α) → Tx α)
    (h : ∀ j, (∀ a, k a = j a) → (x >>= k) = b j) : (x >>= k) = joined k b := h k fun _ => rfl

/-- `shared` where the paths lead to `k` by a word: a `Nat` has no bound of its
    own, and a join carries only what has one. -/
theorem shared_word {α : Type} (x : Tx Nat) (k : Nat → Tx α) (b : (U256 → Tx α) → Tx α)
    (h : ∀ j, (∀ w : U256, k w.val = j w) → (x >>= k) = b j) : (x >>= k) = joined (fun w : U256 => k w.val) b :=
  h (fun w => k w.val) fun _ => rfl

/-- `i` decides the test as the source has it and `j` as it reads now. The
    kernel would count the constants of the test down to see that they agree. -/
theorem split_to {α β : Type} (p : Prop) (i j : Decidable p) {a b : Tx α} {k : α → Tx β} {a' b' : Tx β}
    (ha : (a >>= k) = a') (hb : (b >>= k) = b') : (@_root_.ite _ p i a b >>= k) = @_root_.ite _ p j a' b' := by
  rw [Subsingleton.elim j i]
  split <;> assumption

theorem bind_to {α β γ : Type} {a : Tx α} {f : α → Tx β} {k : β → Tx γ} {g : α → Tx γ} (h : ∀ x, (f x >>= k) = g x) :
    ((a >>= f) >>= k) = a >>= g := by rw [Tx.bind_assoc,funext h]

theorem pure_to {α β : Type} {a : α} {k : α → Tx β} {b : Tx β} (h : k a = b) : ((pure a : Tx α) >>= k) = b := h

theorem last_to {α β : Type} {a : Tx α} {k g : α → Tx β} (h : ∀ x, k x = g x) : (a >>= k) = a >>= g := by rw [funext h]

theorem joined_to {α β : Type} {a : σ → Tx α} {b : (σ → Tx α) → Tx α} {k : α → Tx β} {a' : σ → Tx β} {b' : (σ → Tx β) → Tx β}
    (ha : ∀ x, (a x >>= k) = a' x) (hb : ∀ j j', (∀ x, (j x >>= k) = j' x) → (b j >>= k) = b' j') :
    (joined a b >>= k) = joined a' b' := hb a a' ha

theorem joined_put {τ α : Type} (l : Lane σ τ) (k : σ → α) (b : (σ → α) → α) :
    joined k b = joined (fun y => k (l.get y)) fun j => b fun x => j (l.put x) := by
  unfold joined
  simp only [l.law]

end Link
end Tarn.Tx
