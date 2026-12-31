/- What a program with regions does, as one `Flow`. The body of a region stands
   there once for each call, after an `alias` for each parameter, and what
   follows the call stands where the region goes back. `calls_eval` says that
   the program runs as this flow. It goes by no map between nodes: a program
   and its flow have the same.

   Words that no node reads get no `alias`. A program has them for the return
   address and for what the caller keeps below it on the stack. -/
import Tarn.Tx.Follows

namespace Tarn.Tx.DAG
open Kernel

/-! ### Words that no node reads -/

section quiet
variable {ids : List Nat} {v : Kernel.Env → Nat → Nat} {cd : TxCall}

theorem Same.bind {e e'} (h : Same ids e e') (j a : Nat) : Same ids (bindWord e j a) (bindWord e' j a) := by
  obtain ⟨f,rfl,hf⟩ := h
  rw [bindWord_eq,bindWord_eq]
  refine ⟨put f j a,rfl,fun i hi => ?_⟩
  simp only [put]
  split
  · rfl
  · exact hf i hi

theorem Same.assign : ∀ (js xs : List Nat) {e e'}, Same ids e e' → Same ids (assign e js xs) (assign e' js xs)
  | [],_,_,_,h | _::_,[],_,_,h => h
  | j::js,x::xs,_,_,h => Same.assign js xs (h.bind j x)

private theorem Same.carry : ∀ (js xs : List Nat) {e e'}, Same ids e e' → Same ids (carry e js xs) (carry e' js xs)
  | [],_,_,_,h => h
  | j::js,xs,_,_,h => Same.carry js xs.tail (h.bind j _)

/-- The same while a buffer is open. -/
def Grow.apart (ids : List Nat) : Grow → Bool
  | .loop h _ _ a p => h.js.all (!elem · ids) && a.apart ids && p.apart ids
  | .fork _ a b => a.apart ids && b.apart ids
  | .read _ _ p | .look _ _ p | .said _ _ p | .require _ _ p | .write _ _ _ p | .put _ _ p | .peek _ _ _ _ _ p | .poke _ _ _ _ _ p | .under _ _ p | .bytes _ _ _ _ p | .raw _ _ _ p
  | .part _ _ _ _ p | .reply _ _ _ _ p => p.apart ids
  | .built _ _ _ b _ _ p => b.apart ids && p.apart ids
  | .take _ _ _ p | .clear _ p => p.apart ids
  | .done _ | .next _ _ | .leave _ _ | .relay _ => true

/-- No loop carries one of the words. -/
def Flow.apart (ids : List Nat) : Flow → Bool
  | .loop h a p => h.js.all (!elem · ids) && a.apart ids && p.apart ids
  | .branch _ a b p => a.apart ids && b.apart ids && p.apart ids
  | .choose _ a b => a.apart ids && b.apart ids
  | .read _ _ p | .write _ _ _ p | .log _ _ p | .require _ _ p | .method p | .arg _ _ p | .closed _ _ _ p
  | .ask _ _ _ p | .look _ _ p | .code _ _ _ p | .create _ _ _ _ p | .reply _ _ p | .alias _ _ p => p.apart ids
  | .built _ _ b _ _ p => b.apart ids && p.apart ids
  | _ => true

private theorem out {j : Nat} : ∀ {ids : List Nat}, elem j ids = false → j ∉ ids
  | [],_ => by simp
  | a::ids,h => by
    unfold elem at h
    split at h
    · cases h
    · rename_i ne
      intro m
      rcases List.mem_cons.mp m with rfl | m
      · exact ne rfl
      · exact out h m

private theorem turns {h : Head} {e e' : Kernel.Env} (hv : ∀ {e e'}, Same ids e e' → v e' = v e) (he : Same ids e e')
    {body : Tail → Tail} {rest rest' : Tail} (js : h.js.all (!elem · ids) = true)
    (turn : ∀ (k k' : Tail), (∀ e e' s, Same ids e e' → k e s = k' e' s) → ∀ e e' s, Same ids e e' → body k e s = body k' e' s)
    (last : ∀ e e' s, Same ids e e' → rest e s = rest' e' s) (s : Own) :
    h.eval v body rest e s = h.eval v body rest' e' s := by
  unfold Head.eval
  rw [hv he]
  generalize v e h.count = n
  have go : ∀ r ys s, iterate (fun m ys k => body (h.back (fun ys => rest (h.env e m ys)) k) (h.env e m ys))
      (fun ys => rest (h.env e n ys)) n r ys s = iterate (fun m ys k => body (h.back (fun ys => rest' (h.env e' m ys)) k) (h.env e' m ys))
      (fun ys => rest' (h.env e' n ys)) n r ys s := by
    intro r
    induction r with
    | zero => intro ys s; exact last _ _ s (Same.carry _ _ (he.bind _ _))
    | succ r ih =>
      intro ys s
      refine turn _ _ (fun a b s same => ?_) _ _ s (Same.carry _ _ (he.bind _ _))
      have : h.js.map a.word = h.js.map b.word := List.map_congr_left fun j m =>
        (same.word (out (by simpa using List.all_eq_true.mp js j m))).symm
      exact Head.back_same rfl this (fun _ ys => last _ _ s (Same.carry _ _ (he.bind _ _))) (fun ys => ih ys s)
  exact go _ _ _

private theorem quiet_out (hv : ∀ {e e'}, Same ids e e' → v e' = v e) (ex : Extra) (bs : (Nat → Nat) → (Nat → List Nat) → List Nat) (f : Lead) (o : Out) {k k' : List Nat → Tail}
    {e e' : Kernel.Env} {s} (he : Same ids e e') (hk : ∀ d e e' s, Same ids e e' → k d e s = k' d e' s) :
    o.eval v cd ex (fun e => f.bytes (v e) ++ bs (v e) e.arr) k e s = o.eval v cd ex (fun e => f.bytes (v e) ++ bs (v e) e.arr) k' e' s := by
  have bytes : bs (v e) e'.arr = bs (v e) e.arr := by obtain ⟨f,rfl,_⟩ := he; rfl
  cases o with
  | ret | revert => simp only [Out.eval,hv he]; rw [bytes]
  | log ts =>
    simp only [Out.eval,hv he]
    rw [bytes]
    split
    · rfl
    · exact hk _ _ _ _ he
  | hash j => simp only [Out.eval,hv he]; rw [bytes]; exact hk _ _ _ _ (he.bind _ _)
  | ask q j =>
    simp only [Out.eval,hv he]
    rw [bytes]
    congr 1
    funext d x s
    exact hk _ _ _ _ (he.bind _ _)
  | close => exact hk _ _ _ _ he

private theorem arrs {e e' : Kernel.Env} (h : Same ids e e') : e'.arr = e.arr := by obtain ⟨f,rfl,_⟩ := h; rfl

private theorem Grow.quiet_run (hv : ∀ {e e'}, Same ids e e' → v e' = v e) (ex : Extra) : ∀ (p : Grow) (o o' k k' : Tail),
    p.apart ids = true → (∀ e e' s, Same ids e e' → o e s = o' e' s) → (∀ e e' s, Same ids e e' → k e s = k' e' s) →
    ∀ e e' s, Same ids e e' → p.run v cd ex o k e s = p.run v cd ex o' k' e' s
  | .done _,_,_,_,_,_,ho,hk,_,_,_,he => hk _ _ _ he
  | .read _ _ p,o,o',k,k',h,ho,hk,e,e',s,he => by
    simp only [Grow.run,hv he]
    exact quiet_run hv ex p o o' k k' h ho hk _ _ _ (he.bind _ _)
  | .peek _ _ _ _ _ p,o,o',k,k',h,ho,hk,e,e',s,he => by
    simp only [Grow.run,hv he,arrs he]
    exact quiet_run hv ex p o o' k k' h ho hk _ _ _ (he.bind _ _)
  | .look _ _ p,o,o',k,k',h,ho,hk,e,e',s,he => by
    simp only [Grow.run,hv he]
    congr 1
    funext n
    exact quiet_run hv ex p o o' k k' h ho hk _ _ _ (he.bind _ _)
  | .said _ _ p,o,o',k,k',h,ho,hk,e,e',s,he => by
    simp only [Grow.run,hv he]
    split
    · exact quiet_run hv ex p o o' k k' h ho hk _ _ _ (he.bind _ _)
    · rfl
  | .write _ _ _ p,o,o',k,k',h,ho,hk,e,e',s,he | .require _ _ p,o,o',k,k',h,ho,hk,e,e',s,he => by
    simp only [Grow.run,hv he]
    split
    · rfl
    · exact quiet_run hv ex p o o' k k' h ho hk _ _ _ he
  | .fork _ a b,o,o',k,k',h,ho,hk,e,e',s,he => by
    simp only [Grow.apart,Bool.and_eq_true] at h
    simp only [Grow.run,hv he]
    split
    · exact quiet_run hv ex b o o' k k' h.2 ho hk _ _ _ he
    · exact quiet_run hv ex a o o' k k' h.1 ho hk _ _ _ he
  | .put _ _ p,o,o',k,k',h,ho,hk,e,e',s,he | .under _ _ p,o,o',k,k',h,ho,hk,e,e',s,he | .bytes _ _ _ _ p,o,o',k,k',h,ho,hk,e,e',s,he | .raw _ _ _ p,o,o',k,k',h,ho,hk,e,e',s,he
  | .poke _ _ _ _ _ p,o,o',k,k',h,ho,hk,e,e',s,he | .part _ _ _ _ p,o,o',k,k',h,ho,hk,e,e',s,he => by
    simp only [Grow.run,hv he]
    simp only [lay,layUnder,contents,unders_same (arrs he),arrs he]
    exact quiet_run hv ex p o o' k k' h ho hk _ _ _ (same_refill he _)
  | .reply _ _ _ _ p,o,o',k,k',h,ho,hk,e,e',s,he => by
    simp only [Grow.run,hv he]
    simp only [lay,contents,unders_same (arrs he),arrs he]
    split
    · exact quiet_run hv ex p o o' k k' h ho hk _ _ _ (same_refill he _)
    · rfl
  | .loop h _ _ a p,o,o',k,k',ok,ho,hk,e,e',s,he => by
    simp only [Grow.apart,Bool.and_eq_true] at ok
    simp only [Grow.run,Head.evalB,hv he,contents,unders_same (arrs he),arrs he]
    have last (m ys a s) := quiet_run hv ex p o o' k k' ok.2 ho hk _ _ s (same_refill (Same.carry h.js ys (he.bind h.i m)) a)
    have words {a b : Kernel.Env} (same : Same ids a b) : h.js.map a.word = h.js.map b.word := List.map_congr_left fun j m =>
      (same.word (out (by simpa using List.all_eq_true.mp ok.1.1 j m))).symm
    generalize v e h.count = n
    suffices ∀ r ys bs us s, _ = _ from this n _ _ _ s
    intro r
    induction r with
    | zero => intro ys bs us s; exact last _ _ _ s
    | succ r ih =>
      intro ys bs us s
      refine quiet_run hv ex a _ _ _ _ ok.1.2 (fun a b s same => ?_) (fun a b s same => ?_) _ _ s (same_refill (Same.carry _ _ (he.bind _ _)) _)
      · simp only [words same,unders_same (arrs same),arrs same]
        exact last _ _ _ s
      · show grow _ _ n r _ _ _ s = grow _ _ n r _ _ _ s
        simp only [words same,unders_same (arrs same),arrs same]
        exact ih _ _ _ s
  | .built _ _ _ b f u p,o,o',k,k',h,ho,hk,e,e',s,he => by
    simp only [Grow.apart,Bool.and_eq_true] at h
    simp only [Grow.run,arrs he]
    refine quiet_run hv ex b _ _ _ _ h.1 (fun _ _ _ _ => rfl) (fun a a' s same => ?_) _ _ s (same_refill he _)
    refine quiet_out hv ex (fun _ a => a 0) f.lead u same fun d a a' s same => ?_
    simp only [unders_same (arrs same)]
    exact quiet_run hv _ p o o' k k' h.2 ho hk _ _ _ (same_refill same _)
  | .take f _ u p,o,o',k,k',h,ho,hk,e,e',s,he =>
    quiet_out hv ex (fun v a => trailing v (gathered a f.span.1 f.span.2) f.extra) f.lead u he fun d a a' s same =>
      quiet_run hv _ p o o' k k' h ho hk _ _ _ same
  | .clear _ p,o,o',k,k',h,ho,hk,e,e',s,he => quiet_run hv ex p o o' k k' h ho hk _ _ _ (same_lay he _)
  | .relay _,_,_,_,_,_,_,_,_,_,_,_ => rfl
  | .next _ _,_,_,_,_,_,ho,hk,_,_,_,he => by
    simp only [Grow.run,hv he]
    exact hk _ _ _ (he.assign _ _)
  | .leave _ _,_,_,_,_,_,ho,hk,_,_,_,he => by
    simp only [Grow.run,hv he]
    exact ho _ _ _ (he.assign _ _)

/-- A flow does the same where words differ that no node reads. -/
theorem quiet_eval (hv : ∀ {e e'}, Same ids e e' → v e' = v e) : ∀ (p : Flow) (ex : Extra) (k k' : Tail),
    p.apart ids = true → (∀ e e' s, Same ids e e' → k e s = k' e' s) →
    ∀ e e' s, Same ids e e' → p.eval v cd ex k e s = p.eval v cd ex k' e' s
  | .read _ _ p,ex,k,k',h,hk,e,e',s,he | .arg _ _ p,ex,k,k',h,hk,e,e',s,he | .alias _ _ p,ex,k,k',h,hk,e,e',s,he => by
    simp only [Flow.eval,hv he]
    exact quiet_eval hv p ex k k' h hk _ _ _ (he.bind _ _)
  | .write _ _ _ p,ex,k,k',h,hk,e,e',s,he | .log _ _ p,ex,k,k',h,hk,e,e',s,he => by
    simp only [Flow.eval,hv he]
    split
    · rfl
    · exact quiet_eval hv p ex k k' h hk _ _ _ he
  | .require _ _ p,ex,k,k',h,hk,e,e',s,he => by
    simp only [Flow.eval,hv he]
    split
    · rfl
    · exact quiet_eval hv p ex k k' h hk _ _ _ he
  | .reply _ _ p,ex,k,k',h,hk,e,e',s,he => by
    simp only [Flow.eval,hv he]
    split
    · exact quiet_eval hv p ex k k' h hk _ _ _ (he.bind _ _)
    · rfl
  | .method p,ex,k,k',h,hk,e,e',s,he => by
    simp only [Flow.eval]
    exact quiet_eval hv p ex k k' h hk _ _ _ he
  | .choose _ a b,ex,k,k',h,hk,e,e',s,he => by
    simp only [Flow.apart,Bool.and_eq_true] at h
    simp only [Flow.eval,hv he]
    split
    · exact quiet_eval hv b ex k k' h.2 hk _ _ _ he
    · exact quiet_eval hv a ex k k' h.1 hk _ _ _ he
  | .branch _ a b p,ex,k,k',h,hk,e,e',s,he => by
    simp only [Flow.apart,Bool.and_eq_true] at h
    have next := quiet_eval hv p ex k k' h.2 hk
    simp only [Flow.eval,hv he]
    split
    · exact quiet_eval hv b ex _ _ h.1.2 next _ _ _ he
    · exact quiet_eval hv a ex _ _ h.1.1 next _ _ _ he
  | .closed _ _ _ p,ex,k,k',h,hk,e,e',s,he | .ask _ _ _ p,ex,k,k',h,hk,e,e',s,he
  | .create _ _ _ _ p,ex,k,k',h,hk,e,e',s,he => by
    simp only [Flow.eval,hv he]
    congr 1
    funext d a
    first
      | exact quiet_eval hv p _ k k' h hk _ _ _ (he.bind _ _)
      | (funext s; exact quiet_eval hv p _ k k' h hk _ _ _ (he.bind _ _))
  | .look _ _ p,ex,k,k',h,hk,e,e',s,he => by
    simp only [Flow.eval,hv he]
    congr 1
    funext n
    exact quiet_eval hv p ex k k' h hk _ _ _ (he.bind _ _)
  | .code _ _ _ p,ex,k,k',h,hk,e,e',s,he => by
    simp only [Flow.eval,hv he]
    congr 1
    funext bs
    exact quiet_eval hv p ex k k' h hk _ _ _ (he.assign _ _)
  | .loop _ a p,ex,k,k',h,hk,e,e',s,he => by
    simp only [Flow.apart,Bool.and_eq_true] at h
    simp only [Flow.eval]
    exact turns hv he h.1.1 (fun k k' hk e e' s he => quiet_eval hv a ex k k' h.1.2 hk e e' s he)
      (fun e e' s he => quiet_eval hv p ex k k' h.2 hk e e' s he) s
  | .next _ _,_,_,_,_,hk,e,e',s,he => by
    simp only [Flow.eval,hv he]
    exact hk _ _ _ (he.assign _ _)
  | .pass,_,_,_,_,hk,e,e',s,he => hk e e' s he
  | .built _ _ b l o p,ex,k,k',h,hk,e,e',s,he => by
    simp only [Flow.apart,Bool.and_eq_true] at h
    simp only [Flow.eval]
    refine b.quiet_run hv ex _ _ _ _ h.1 (fun _ _ _ _ => rfl) (fun a a' s same => ?_) _ _ s (same_refill he _)
    refine quiet_out hv ex (fun _ a => a 0) l o same fun d c c' s it => ?_
    rw [show e'.arr = e.arr by obtain ⟨f,rfl,_⟩ := he; rfl]
    exact quiet_eval hv p _ k k' h.2 hk _ _ _ (same_refill it _)
  | .revert _,_,_,_,_,_,_,_,_,he | .buffer _ _,_,_,_,_,_,_,_,_,he | .finish _,_,_,_,_,_,_,_,_,he
  | .deploy _,_,_,_,_,_,_,_,_,he | .destroys _,_,_,_,_,_,_,_,_,he | .relay _,_,_,_,_,_,_,_,_,he => by
    simp only [Flow.eval,hv he]

end quiet

/-! ### A call put back in its place -/

/-- An `alias` for each parameter below `n`, from the first on. -/
def aliased (n : Nat) : List Nat → List Nat → Flow → Flow
  | p::ps,x::xs,rest => cond (Nat.blt p n) (.alias x p (aliased n ps xs rest)) (aliased n ps xs rest)
  | _,_,rest => rest

/-- What an exit stands for, where `next t k` is what a program does from label
    `t` on and `k` follows the region. Nothing follows a `stop`. -/
def Exit.whole (n : Nat) (next : Nat → Flow → Flow) (k : Flow) : Exit → Flow
  | .stop => .pass
  | .goto t => next t k
  | .branch i a b => .choose i (next a k) (next b k)
  | .call f r ps xs => aliased n ps xs (next f (next r k))
  | .back => k

/-- All that a program over `n` nodes does from label `t` on. -/
def spliced (n : Nat) : List Block → Nat → Flow → Flow
  | [],_,_ => .pass
  | b::bs,t,k => cond (Nat.beq t bs.length) (b.body.splice (b.exit.whole n (spliced n bs) k)) (spliced n bs t k)

/-- The words from `n` on that the calls bind. -/
def extras (n : Nat) (bs : List Block) : List Nat :=
  bs.flatMap fun b => match b.exit with
    | .call _ _ ps _ => ps.filter (!Nat.blt · n)
    | _ => []

/-- An exit of a program may be put in its place. The arguments of a call are
    nodes before each word that the call binds, so that these can be aliased
    one after another. -/
def Exit.wired (n : Nat) (next : Nat → Flow → Flow) (ok : Nat → Flow → Bool) (k : Flow) : Exit → Bool
  | .stop | .back => true
  | .goto t => ok t k
  | .branch _ a b => ok a k && ok b k
  | .call f r ps xs => Nat.beq ps.length xs.length &&
      (ps.zip xs).all (fun p => !Nat.blt p.1 n || ps.all (Nat.blt p.2)) && ok f (next r k) && ok r k

def wired (n : Nat) (ids : List Nat) : List Block → Nat → Flow → Bool
  | [],_,_ => true
  | b::bs,t,k => cond (Nat.beq t bs.length)
      (b.body.apart ids && b.body.hands (b.exit.whole n (spliced n bs) k).deaf &&
        b.exit.wired n (spliced n bs) (wired n ids bs) k)
      (wired n ids bs t k)

section splice
variable {g : Nodes} {cd : TxCall} {ids : List Nat}

/-- Every word that a node reads is below the number of nodes. -/
private theorem unread : ∀ (g : Nodes) i, named i g = true → (∀ j ∈ ids, i + g.length ≤ j) → g.all (avoids ids) = true
  | [],_,_,_ => rfl
  | nd::g,i,h,far => by
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp h
    rw [List.all_cons,unread g (i+1) b (fun j m => by have := far j m; simp only [List.length_cons] at this; omega),Bool.and_true]
    cases nd <;> first | contradiction | rfl | skip
    rename_i k
    have eq := Nat.eq_of_beq_eq_true a
    simp only [avoids]
    cases h : elem k ids
    · rfl
    · exfalso
      have mem : k ∈ ids := by
        clear far b
        induction ids with
        | nil => cases h
        | cons x xs ih =>
          unfold elem at h
          split at h
          · rename_i e; exact e ▸ List.mem_cons_self
          · exact List.mem_cons_of_mem _ (ih h)
      have := far k mem
      simp only [List.length_cons] at this
      omega

private theorem quiet_value (hn : named 0 g = true) (far : ∀ j ∈ ids, g.length ≤ j) {e e'} (h : Same ids e e') :
    value g cd e' = value g cd e := by
  funext i
  have all := unread (ids := ids) g 0 hn (by simpa using far)
  exact steady (n := i+1) (List.all_eq_true.mpr fun x m => List.all_eq_true.mp all x (List.mem_of_mem_take m))
    (Nat.lt_succ_self i) h

/-- Binding a call's words at once, or one after another without those that no
    node reads. `o` is where the call was made. -/
private theorem aliased_eval (hn : named 0 g = true) (ex : Extra) (K : Tail) (o : Kernel.Env) (all : List Nat) (rest : Flow)
    {k : Tail} (hk : ∀ e e' s, Same ids e e' → k e' s = rest.eval (value g cd) cd ex K e s) (s : Own) :
    ∀ (ps xs : List Nat) (e e' : Kernel.Env), (∀ p ∈ ps, p ∈ all) → (∀ p ∈ ps, g.length ≤ p → p ∈ ids) →
      (ps.zip xs).all (fun p => !Nat.blt p.1 g.length || all.all (Nat.blt p.2)) = true → ps.length = xs.length →
      (∀ x, all.all (Nat.blt x) = true → value g cd e x = value g cd o x) → Same ids e e' →
      k (assign e' ps (handed (value g cd o) xs)) s = (aliased g.length ps xs rest).eval (value g cd) cd ex K e s
  | [],[],e,e',_,_,_,_,_,he => hk e e' s he
  | [],_::_,_,_,_,_,_,l,_,_ | _::_,[],_,_,_,_,_,l,_,_ => by cases l
  | p::ps,x::xs,e,e',mem,far,ok,l,keep,he => by
    simp only [List.zip_cons_cons,List.all_cons,Bool.and_eq_true] at ok
    have on := aliased_eval hn ex K o all rest hk s ps xs
    unfold aliased
    cases lt : Nat.blt p g.length
    · rw [Bool.cond_false]
      refine on e (bindWord e' p (value g cd o x % W)) (fun q m => mem q (List.mem_cons_of_mem _ m))
        (fun q m => far q (List.mem_cons_of_mem _ m)) ok.2 (Nat.succ.inj l) keep ?_
      have here : p ∈ ids := far p List.mem_cons_self (Nat.not_lt.mp fun h => by rw [Nat.blt_eq.mpr h] at lt; cases lt)
      exact he.trans (same_bind e' p _) (fun _ h => h) (fun q m => by rw [List.mem_singleton.mp m]; exact here)
    · rw [Bool.cond_true]
      simp only [Flow.eval]
      have before : all.all (Nat.blt x) = true := by simpa [lt] using ok.1
      rw [keep x before]
      refine on _ _ (fun q m => mem q (List.mem_cons_of_mem _ m)) (fun q m => far q (List.mem_cons_of_mem _ m)) ok.2
        (Nat.succ.inj l) (fun y hy => ?_) (he.bind p _)
      rw [value_bind hn (Nat.blt_eq.mp (List.all_eq_true.mp hy p (mem p List.mem_cons_self)))]
      exact keep y hy

/-- A turn may tail-call a procedure, but every control edge must
    reach a valid label and return through the supplied continuation. -/
def Exit.returning (next : Nat → Bool) : Exit → Bool
  | .stop => false
  | .back => true
  | .goto t => next t
  | .branch _ a b | .call a b .. => next a && next b

def returning : List Block → Nat → Bool
  | [],_ => false
  | b::bs,t => cond (Nat.beq t bs.length) (b.exit.returning (returning bs)) (returning bs t)

/-- The blocks from a label on do what their flow does. `K` is what follows the
    region that they are in, and `k` its flow. -/
private theorem calls_to (hn : named 0 g = true) (far : ∀ j ∈ ids, g.length ≤ j) (ex : Extra) (last : Tail) : ∀ (bs : List Block),
    (∀ b ∈ bs, ∀ f r ps xs, b.exit = .call f r ps xs → ∀ p ∈ ps, g.length ≤ p → p ∈ ids) →
    ∀ (t : Nat) (k : Flow) (K : Tail), wired g.length ids bs t k = true →
    (last = (fun _ _ => .halts) ∨ returning bs t = true) →
    (∀ e e' s, Same ids e e' → K e' s = k.eval (value g cd) cd ex last e s) →
    ∀ e e' s, Same ids e e' → evalFrom (value g cd) cd ex bs t K e' s =
      (spliced g.length bs t k).eval (value g cd) cd ex last e s
  | [],_,_,_,_,_,done,_,_,_,_,_ => by
    rcases done with rfl | h
    · rfl
    · cases h
  | b::bs,all,t,k,K,ok,done,hk,e,e',s,he => by
    have rest := calls_to hn far ex last bs fun b m => all b (List.mem_cons_of_mem _ m)
    unfold wired at ok
    unfold returning at done
    unfold evalFrom spliced
    split
    · rename_i eq
      rw [show Nat.beq t bs.length = true from Nat.beq_eq.mpr eq,Bool.cond_true] at ok done ⊢
      simp only [Bool.and_eq_true] at ok
      obtain ⟨⟨apart,hands⟩,ok⟩ := ok
      rw [splice_eval _ _ _ _ _ ex hands]
      refine (quiet_eval (ids := ids) (fun h => quiet_value hn far h) b.body ex _ _ apart (fun e e' s he => ?_) e e' s he).symm
      cases hx : b.exit with
      | stop =>
        rw [hx] at done
        rcases done with rfl | h
        · rfl
        · cases h
      | back => exact (hk e e' s he).symm
      | goto t => rw [hx] at ok done; exact (rest t k K ok done hk e e' s he).symm
      | branch i x y =>
        simp only [hx,Exit.returning,Bool.and_eq_true] at done
        simp only [hx,Exit.wired,Bool.and_eq_true] at ok
        simp only [Exit.eval,Exit.whole,Flow.eval,quiet_value (cd := cd) hn far he]
        split
        · exact (rest y k K ok.2 (done.imp_right And.right) hk e e' s he).symm
        · exact (rest x k K ok.1 (done.imp_right And.left) hk e e' s he).symm
      | call f r ps xs =>
        simp only [hx,Exit.returning,Bool.and_eq_true] at done
        simp only [hx,Exit.wired,Bool.and_eq_true] at ok
        obtain ⟨⟨⟨len,args⟩,inner⟩,after⟩ := ok
        simp only [Exit.eval,Exit.whole]
        rw [quiet_value (cd := cd) hn far he]
        exact (aliased_eval hn ex _ e ps _ (fun e e' s he => rest f _ _ inner (done.imp_right And.left) (fun e e' s he => rest r k K after (done.imp_right And.right) hk e e' s he) e e' s he)
          s ps xs e e' (fun _ m => m) (all b List.mem_cons_self f r ps xs hx) args (Nat.eq_of_beq_eq_true len) (fun _ _ => rfl) he).symm
    · rename_i ne
      rw [show Nat.beq t bs.length = false from Bool.eq_false_iff.mpr fun h => ne (Nat.beq_eq.mp h),Bool.cond_false] at ok done ⊢
      exact rest t k K ok done hk e e' s he

/-- The blocks from a label on do what their flow does. `K` is what follows the
    region that they are in, and `k` its flow. -/
theorem calls_eval (hn : named 0 g = true) (far : ∀ j ∈ ids, g.length ≤ j) (ex : Extra) : ∀ (bs : List Block),
    (∀ b ∈ bs, ∀ f r ps xs, b.exit = .call f r ps xs → ∀ p ∈ ps, g.length ≤ p → p ∈ ids) →
    ∀ (t : Nat) (k : Flow) (K : Tail), wired g.length ids bs t k = true →
    (∀ e e' s, Same ids e e' → K e' s = k.eval (value g cd) cd ex (fun _ _ => .halts) e s) →
    ∀ e e' s, Same ids e e' → evalFrom (value g cd) cd ex bs t K e' s =
      (spliced g.length bs t k).eval (value g cd) cd ex (fun _ _ => .halts) e s :=
  fun bs all t k K ok => calls_to hn far ex _ bs all t k K ok (.inl rfl)

end splice

/-- The blocks are `a`, with the body of a region for each of its calls. -/
def recalls (bs : List Block) (a : Entry) : Bool :=
  let n := a.nodes.length
  decide (spliced n bs (bs.length-1) .pass = a.body.splice .pass) && wired n (extras n bs) bs (bs.length-1) .pass &&
    a.body.hands true

private theorem extras_far (n : Nat) (bs : List Block) : ∀ j ∈ extras n bs, n ≤ j := by
  intro j m
  obtain ⟨b,_,m⟩ := List.mem_flatMap.mp m
  cases hx : b.exit <;> rw [hx] at m <;> first | (cases m; done) | skip
  have := (List.mem_filter.mp m).2
  exact Nat.not_lt.mp fun lt => by rw [Nat.blt_eq.mpr lt] at this; cases this

private theorem extras_cover (n : Nat) (bs : List Block) :
    ∀ b ∈ bs, ∀ f r ps xs, b.exit = .call f r ps xs → ∀ p ∈ ps, n ≤ p → p ∈ extras n bs := by
  intro b m f r ps xs hx p mp far
  refine List.mem_flatMap.mpr ⟨b,m,?_⟩
  rw [hx]
  refine List.mem_filter.mpr ⟨mp,?_⟩
  cases lt : Nat.blt p n
  · rfl
  · exact absurd (Nat.blt_eq.mp lt) (Nat.not_lt.mpr far)

/-- Unfold just the requested procedure. The continuation need only agree
    on the words visible to its caller. Other procedures may retain calls. -/
theorem procedure_eval {g : Nodes} {bs : List Block} {t : Nat} {cd : TxCall} {ex : Extra}
    {K : Tail} {k : Flow} (hn : named 0 g = true)
    (ok : wired g.length (extras g.length bs) bs t k = true)
    (hk : ∀ e e' s, Same (extras g.length bs) e e' →
      K e' s = k.eval (value g cd) cd ex (fun _ _ => .halts) e s) :
    evalFrom (value g cd) cd ex bs t K =
      (spliced g.length bs t k).eval (value g cd) cd ex (fun _ _ => .halts) := by
  funext e s
  refine calls_eval hn ?_ ex bs ?_ t k K ok hk e e s (.refl _ _)
  · exact extras_far _ _
  · exact extras_cover _ _

/-- A turn can run a procedure graph and then bind its next state.
    Both continuing and early exits use the original head's back edge.
    A stop or a dangling callee cannot stand for that edge. -/
theorem Head.procedure_turn {g : Nodes} {bs : List Block} {t : Nat} {cd : TxCall} {ex : Extra}
    {h : Head} {ys : List Nat} (hn : named 0 g = true)
    (ok : wired g.length (extras g.length bs) bs t (.next h.js ys) = true)
    (done : returning bs t = true)
    (live : h.js.all (!elem · (extras g.length bs)) = true)
    (leave on : List Nat → Own → Run) :
    evalFrom (value g cd) cd ex bs t ((Flow.next h.js ys).eval (value g cd) cd ex (h.back leave on)) =
      (spliced g.length bs t (.next h.js ys)).eval (value g cd) cd ex (h.back leave on) := by
  funext e s
  have far := extras_far g.length bs
  refine calls_to hn far ex _ bs (extras_cover _ _) t _ _ ok (.inr done) ?_ e e s (.refl _ _)
  intro a b s same
  simp only [Flow.eval,quiet_value (cd := cd) hn far same]
  have after := same.assign h.js (ys.map (value g cd a))
  have words := List.map_congr_left (l := h.js)
    (fun j m => after.word (j := j) (out (by simpa using List.all_eq_true.mp live j m)))
  unfold Head.back
  rw [Head.left_same rfl words,words]

/-- Run a returning program on each iteration, feeding the indicated
    result nodes back to the loop's state words. -/
def Head.runProcedure (h : Head) (g : Nodes) (cd : TxCall) (ex : Extra)
    (bs : List Block) (t : Nat) (ys : List Nat) (rest : Tail) : Tail :=
  h.eval (value g cd) (fun k =>
    evalFrom (value g cd) cd ex bs t ((Flow.next h.js ys).eval (value g cd) cd ex k)) rest

theorem Head.runProcedure_eq {g : Nodes} {bs : List Block} {t : Nat} {cd : TxCall} {ex : Extra}
    {h : Head} {ys : List Nat} (hn : named 0 g = true)
    (ok : wired g.length (extras g.length bs) bs t (.next h.js ys) = true)
    (done : returning bs t = true)
    (live : h.js.all (!elem · (extras g.length bs)) = true) (rest : Tail) :
    h.runProcedure g cd ex bs t ys rest =
      h.eval (value g cd) ((spliced g.length bs t (.next h.js ys)).eval (value g cd) cd ex) rest := by
  unfold Head.runProcedure Head.eval
  simp only [Head.procedure_turn hn ok done live]

/-- A mix of residual calls and inlined sites implements the same program
    if both routings expand to the same flow over the same nodes. -/
theorem Program.selective {g : Nodes} {a b : List Block} (hn : named 0 g = true)
    (ha : wired g.length (extras g.length a) a (a.length-1) .pass = true)
    (hb : wired g.length (extras g.length b) b (b.length-1) .pass = true)
    (same : spliced g.length a (a.length-1) .pass = spliced g.length b (b.length-1) .pass) :
    (Program.mk g a).runWith = (Program.mk g b).runWith := by
  funext image args cd s
  unfold Program.runWith
  dsimp only
  rw [procedure_eval hn ha (fun _ _ _ _ => rfl),procedure_eval hn hb (fun _ _ _ _ => rfl),same]

theorem Program.same_calls {bs : List Block} {a : Entry} (hn : named 0 a.nodes = true) (h : recalls bs a = true)
    (image args : List Nat) : (⟨a.nodes,bs⟩ : Program).runWith image args = a.runWith image args := by
  simp only [recalls,Bool.and_eq_true,decide_eq_true_eq] at h
  funext cd s
  unfold Program.runWith Entry.runWith Flow.run
  dsimp only
  rw [procedure_eval hn h.1.2 (fun _ _ _ _ => rfl),h.1.1,splice_eval _ _ .pass _ _ _ h.2]
  rfl

/-- The proof before placement refers only to procedure parameters. The
    certificate can specialize stack depths or inline individual calls. -/
theorem Program.does_selective {a b : Entry} {source bs : List Block} {w l code info n}
    (same : b.Same a) (v : Valid b.nodes w) (names : named 0 b.nodes = true)
    (src : recalls source b = true)
    (ok : wired b.nodes.length (extras b.nodes.length bs) bs (bs.length-1) .pass = true)
    (expanded : spliced b.nodes.length bs (bs.length-1) .pass =
      spliced b.nodes.length source (source.length-1) .pass)
    (start : (⟨b.nodes,bs⟩ : Program).starts info = true) (count : bs.length = n)
    (checked : stretchOk b.nodes w l code info bs n = true) : Does code l.image l.data a := by
  subst count
  have routes := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp src).1).2
  refine Program.does_of ((Program.selective names ok routes expanded).trans ?_) v start checked
  exact funext fun image => funext fun args => (Program.same_calls names src image args).trans (same image args)

/-- `Program.does` for a program with regions. -/
theorem Program.does_calls {a b : Entry} {bs : List Block} {w l code info n} (same : b.Same a) (v : Valid b.nodes w)
    (names : named 0 b.nodes = true) (is : recalls bs b = true) (start : (⟨b.nodes,bs⟩ : Program).starts info = true)
    (count : bs.length = n) (ok : stretchOk b.nodes w l code info bs n = true) : Does code l.image l.data a := by
  subst count
  exact Program.does_of
    (funext fun image => funext fun args => (Program.same_calls names is image args).trans (same image args)) v start ok

/-- info: 'Tarn.Tx.DAG.Program.same_calls' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Program.same_calls

/-- info: 'Tarn.Tx.DAG.Program.does_calls' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Program.does_calls

end Tarn.Tx.DAG
