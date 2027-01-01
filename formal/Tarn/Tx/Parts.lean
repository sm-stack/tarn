/- Checks of a large entry in parts. The kernel keeps what it computes until
   a declaration ends, so what it holds at once goes with the largest one.
   Each theorem here puts together what several declarations found. The
   checks are those of `Flow`, `Fuse` and `Tidy`: no rule is added and none
   is left out. A part names where it ends, and nothing trusts that. -/
import Tarn.Tx.TidyProof
import Tarn.Tx.Obligation

namespace Tarn.Tx.DAG
open Kernel

/-- Every entry of an ordered frame is a word. For an unchanged word
    variable, a bound on the index replaces a walk down that frame. -/
def wordFact (t : Tries) (slots k : Nat) : Bool :=
  match t.facts.get k with
  | some (.node ⟨x,.is i,[]⟩) =>
    match t.low.bare.node x with
    | some (.wvar j) => decide (j < slots ∧ t.mid.bare.node i = some (.wvar j))
    | _ => false
  | _ => false

private theorem wordSlot {j n : Nat} (lt : j < n) : nth? (List.replicate n W) j = some W := by
  induction n generalizing j with
  | zero => omega
  | succ n ih =>
    rw [List.replicate_succ]
    cases j with
    | zero => rfl
    | succ j => exact ih (Nat.lt_of_succ_lt_succ lt)

private theorem wordFact_ok {t : Tries} {w : Witness} {k : Nat}
    (h : wordFact t (w.mid.length + w.ids.length) k = true) :
    factOk P w.frame t.mid.bare t.low.bare t.facts k = true := by
  unfold wordFact at h
  split at h <;> try contradiction
  rename_i x i fact
  split at h <;> try contradiction
  rename_i j low
  obtain ⟨lt,mid⟩ := of_decide_eq_true h
  simp only [factOk,fact,factAt,low,readsOk,ruleOk,mid,Witness.frame,wordSlot lt,
    (show (j == j) = true from Nat.beq_refl j),decide_true,Bool.true_or,Bool.true_and]

def wordFacts (t : Tries) (w : Witness) (lo : Nat) : Nat → Bool
  | 0 => true
  | n+1 =>
    (wordFact t (w.mid.length + w.ids.length) (lo+n) ||
      factOk P w.frame t.mid.bare t.low.bare t.facts (lo+n)) && wordFacts t w lo n

theorem wordFacts_ok {t w lo n} (h : wordFacts t w lo n = true) :
    Stretch.facts.ok t w lo n = true := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [wordFacts,Bool.and_eq_true,Bool.or_eq_true] at h
    exact Bool.and_eq_true_iff.mpr ⟨h.1.elim wordFact_ok id,ih h.2⟩


/-! ### A trie of a list -/

/-- From `lo` on `t` holds `n` nodes of `g`, and the rest after them. -/
theorem holds_join {t : Trie Kernel.Node} : ∀ (g : Nodes) (lo n : Nat),
    t.holds (g.take n) lo = true → t.holds (g.drop n) (lo+n) = true → t.holds g lo = true
  | [],_,_,_,_ => rfl
  | _::_,lo,0,_,h => by rwa [List.drop_zero,Nat.add_zero] at h
  | x::g,lo,n+1,h,h' => by
    simp only [List.take_succ_cons,Trie.holds,Bool.and_eq_true] at h ⊢
    rw [List.drop_succ_cons,← Nat.add_assoc,Nat.add_right_comm] at h'
    exact ⟨h.1,holds_join g (lo+1) n h.2 h'⟩

/-- From `lo` on `t` holds the nodes `g`, and the last is before `hi`. -/
def Lists (t : Trie Kernel.Node) (g : Nodes) (lo hi : Nat) : Prop := t.holds g lo = true ∧ lo + g.length = hi

theorem lists_last {t : Trie Kernel.Node} {g : Nodes} {lo hi : Nat}
    (h : (t.holds g lo && Nat.beq (lo + g.length) hi) = true) : Lists t g lo hi := by
  rw [Bool.and_eq_true] at h
  exact ⟨h.1,Nat.eq_of_beq_eq_true h.2⟩

/-- `n` nodes of `g` and then `rest`. No part goes through the nodes of
    another: each names what the one before it left. -/
theorem lists_next {t : Trie Kernel.Node} {g rest : Nodes} {lo hi : Nat} (n : Nat)
    (next : g.drop n = rest) (h : t.holds (g.take n) lo = true)
    (more : Nat.blt (lo+n) hi = true) (after : Lists t rest (lo+n) hi) : Lists t g lo hi := by
  subst next
  refine ⟨holds_join g lo n h after.1,?_⟩
  have size := after.2
  have more := Nat.blt_eq.mp more
  rw [List.length_drop] at size
  omega

theorem graph_of {g : Nodes} {x : Graph} (h : Lists x.nodes g 0 x.size) : x.Valid g := by
  have size := h.2
  rw [Nat.zero_add] at size
  simp [Graph.Valid,Kernel.graphOk,h.1,size]

/-! ### What `fuse` and `tidied` leave -/

/-- What `fuse` leaves of a flow, from a trie that is checked already. -/
def fusedBody (x : Graph) (p : Flow) : Flow := prune x.bare x.size false (forward x.bare x.size [] p)

theorem fused_with {a : Entry} {p : Flow} {x : Graph} (v : x.Valid a.nodes) (hn : named 0 a.nodes = true)
    (h : p = fusedBody x a.body) : (⟨a.nodes,p⟩ : Entry).Same a := by
  subst h
  intro image args
  funext cd s
  have hc : CtxOk a.nodes x.bare := ⟨v,rfl⟩
  unfold Entry.runWith fusedBody
  dsimp only
  rw [prune_eval hc hn _ _ false nofun]
  exact forward_eval hc hn _ _ _ _ _ _ _ (fun _ h => by cases h)

/-- `Match.fits` where both tries are checked already. -/
theorem fits_of {a b : Entry} {x y : Graph} {to bits : Trie Nat} (hx : x.Valid a.nodes) (hy : y.Valid b.nodes)
    (na : named 0 a.nodes = true) (rest : (named 0 b.nodes && (Match.mk x.bare y.bare to bits).worded a.body) = true) :
    (Match.mk x.bare y.bare to bits).fits a b = true := by
  obtain ⟨nb,w⟩ := Bool.and_eq_true_iff.mp rest
  simp only [Match.fits,Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨hx,hy⟩,by cases a.nodes <;> rfl⟩,by cases b.nodes <;> rfl⟩,na⟩,nb⟩,w⟩

/-- What the second entry knows on one way of a `choose` or a `branch`. -/
def Match.side (m : Match) (yes : Bool) : Flow → Plan → Seen → Seen
  | .choose i _ _,pl,st | .branch i _ _ _,pl,st => m.know 16 yes i (m.visits pl.size pl.lo st)
  | _,_,st => st

def Plan.side (yes : Bool) (pl : Plan) : Plan := cond yes pl.next pl.other

/-- Both flows are a `choose` of one word. -/
def Match.forks (m : Match) (st : Seen) (pl : Plan) : Flow → Flow → Bool
  | .choose i _ _,.choose i' _ _ => m.like (m.visits pl.size pl.lo st) i i'
  | _,_ => false

/-- What follows a step. The ways of a `choose` are two, and `yes` says which. -/
def Flow.onto (yes : Bool) : Flow → Flow
  | .require _ _ p | .read _ _ p | .write _ _ _ p | .log _ _ p | .arg _ _ p | .closed _ _ _ p | .ask _ _ _ p
  | .look _ _ p | .code _ _ _ p | .create _ _ _ _ p | .reply _ _ p | .alias _ _ p | .branch _ _ _ p | .loop _ _ p
  | .built _ _ _ _ _ p => p
  | .choose _ a b => cond yes a b
  | p => p

def Flow.arm (yes : Bool) : Flow → Flow
  | .branch _ a b _ => cond yes a b
  | p => p

/-! ### `follow` in parts

`Follows` is what `follow` shows, by itself for a stretch of a way. A stretch
ends in `pass` with what is known there as its goal (`Goal.join`), and what
comes after starts from that. A choice, a loop and a `branch` go on in parts of
their own. -/

/-- The first `n` steps. A choice with a reverting false arm can be cut
    like a guard. Keep the entire revert in the prefix and continue only
    down the true arm, even when the other flow uses a `require`. -/
def Flow.take : Flow → Nat → Flow
  | _,0 => .pass
  | .read q j p,n+1 => .read q j (p.take n)
  | .write t x y p,n+1 => .write t x y (p.take n)
  | .log d ts p,n+1 => .log d ts (p.take n)
  | .branch i a b p,n+1 => .branch i a b (p.take n)
  | .require i d p,n+1 => .require i d (p.take n)
  | .choose i p (.revert d),n+1 => .choose i (p.take n) (.revert d)
  | .method p,n+1 => .method (p.take n)
  | .arg i j p,n+1 => .arg i j (p.take n)
  | .closed pc xs j p,n+1 => .closed pc xs j (p.take n)
  | .ask q x j p,n+1 => .ask q x j (p.take n)
  | .look q j p,n+1 => .look q j (p.take n)
  | .code a off js p,n+1 => .code a off js (p.take n)
  | .create a salt x j p,n+1 => .create a salt x j (p.take n)
  | .reply off j p,n+1 => .reply off j (p.take n)
  | .loop h a p,n+1 => .loop h a (p.take n)
  | .alias y j p,n+1 => .alias y j (p.take n)
  | .built base start b l o p,n+1 => .built base start b l o (p.take n)
  | _,_ => .pass

/-- What `take` leaves. -/
def Flow.drop : Flow → Nat → Flow
  | p,0 => p
  | .read _ _ p,n+1 | .write _ _ _ p,n+1 | .log _ _ p,n+1 | .branch _ _ _ p,n+1 | .require _ _ p,n+1 | .method p,n+1
  | .arg _ _ p,n+1 | .closed _ _ _ p,n+1 | .ask _ _ _ p,n+1 | .look _ _ p,n+1 | .code _ _ _ p,n+1 | .create _ _ _ _ p,n+1
  | .reply _ _ p,n+1 | .loop _ _ p,n+1 | .alias _ _ p,n+1 | .built _ _ _ _ _ p,n+1 => p.drop n
  | .choose _ p (.revert _),n+1 => p.drop n
  | p,_ => p

/-- The plan of what `Flow.drop` leaves. -/
def Plan.drop : Flow → Nat → Plan → Plan
  | _,0,pl => pl
  | .choose _ p (.revert _),n+1,pl => drop p n pl.next
  | .branch _ _ _ p,n+1,pl => drop p n pl.other.other
  | .loop _ _ p,n+1,pl => drop p n pl.other
  | .read _ _ p,n+1,pl | .write _ _ _ p,n+1,pl | .log _ _ p,n+1,pl | .require _ _ p,n+1,pl | .method p,n+1,pl
  | .arg _ _ p,n+1,pl | .closed _ _ _ p,n+1,pl | .ask _ _ _ p,n+1,pl | .look _ _ p,n+1,pl | .code _ _ _ p,n+1,pl
  | .create _ _ _ _ p,n+1,pl | .reply _ _ p,n+1,pl | .alias _ _ p,n+1,pl | .built _ _ _ _ _ p,n+1,pl => drop p n pl.next
  | _,_,pl => pl

/-- The return buffer is no part of `Seen`, so either the steps before a cut
    leave it alone or those after it do not read it. -/
theorem take_eval (v cd) : ∀ (p : Flow) (n : Nat) (ex : Extra) (k : Tail), ((p.take n).still || (p.drop n).deaf) = true →
    (p.take n).eval v cd ex ((p.drop n).eval v cd ex k) = p.eval v cd ex k := by
  intro p
  induction p with
  | read _ _ p ih | write _ _ _ p ih | log _ _ p ih | require _ _ p ih | method p ih | arg _ _ p ih | look _ _ p ih | code _ _ _ p ih
  | reply _ _ p ih | alias _ _ p ih =>
    intro n ex k h
    cases n with
    | zero => rfl
    | succ n => simp only [Flow.take,Flow.drop,Flow.eval] at h ⊢; rw [ih n ex k h]
  | choose i p q ih _ =>
    intro n ex k h
    cases n with
    | zero => rfl
    | succ n =>
      cases q <;> try rfl
      simp only [Flow.take,Flow.drop,Flow.still,Bool.and_true] at h
      simp only [Flow.take,Flow.drop,Flow.eval,ih n ex k h]
  | branch i a b p _ _ ih =>
    intro n ex k h
    cases n with
    | zero => rfl
    | succ n =>
      simp only [Flow.take,Flow.drop,Flow.eval] at h ⊢
      rw [ih n ex k (by simp only [Flow.still,Bool.or_eq_true,Bool.and_eq_true] at h ⊢; exact h.imp (·.2) id)]
  | loop hd a p _ ih =>
    intro n ex k h
    cases n with
    | zero => rfl
    | succ n =>
      simp only [Flow.take,Flow.drop,Flow.eval] at h ⊢
      rw [ih n ex k (by simp only [Flow.still,Bool.or_eq_true,Bool.and_eq_true] at h ⊢; exact h.imp (·.2) id)]
  | closed _ _ _ p ih | ask _ _ _ p ih | create _ _ _ _ p ih =>
    intro n ex k h
    cases n with
    | zero => rfl
    | succ n =>
      simp only [Flow.take,Flow.drop,Flow.still,Bool.false_or,Flow.eval] at h ⊢
      have go (d : List Nat) : (p.take n).eval v cd {ex with ret := d} ((p.drop n).eval v cd ex k) = p.eval v cd {ex with ret := d} k := by
        rw [← deaf_eval v cd ex d _ k h]; exact ih n _ k (by rw [h,Bool.or_true])
      simp only [go]
  | built base start b l o p ih =>
    intro n ex k h
    cases n with
    | zero => rfl
    | succ n =>
      simp only [Flow.take,Flow.drop,Flow.eval] at h ⊢
      cases o with
      | ask q j =>
        simp only [Flow.still,Out.still,Bool.and_false,Bool.false_and,Bool.false_or] at h
        have go (d : List Nat) : (p.take n).eval v cd {ex with ret := d} ((p.drop n).eval v cd ex k) = p.eval v cd {ex with ret := d} k := by
          rw [← deaf_eval v cd ex d _ k h]; exact ih n _ k (by rw [h,Bool.or_true])
        simp only [go]
      | ret | revert => rfl
      | log | hash | close =>
        have go := ih n ex k (by simp only [Flow.still,Bool.or_eq_true,Bool.and_eq_true] at h ⊢; exact h.imp (·.2) id)
        funext e s
        congr 1; funext e s
        simp only [Out.eval,go]
  | _ => intro n ex k _; cases n <;> rfl

theorem drop_buffered : ∀ {p : Flow} {n : Nat}, (p.drop n).buffered = true → p.buffered = true := by
  intro p
  induction p with
  | read _ _ p ih | write _ _ _ p ih | log _ _ p ih | require _ _ p ih | method p ih | arg _ _ p ih | look _ _ p ih | code _ _ _ p ih
  | reply _ _ p ih | alias _ _ p ih | closed _ _ _ p ih | ask _ _ _ p ih | create _ _ _ _ p ih =>
    intro n h; cases n with
    | zero => exact h
    | succ n => exact ih (n := n) h
  | branch _ _ _ p _ _ ih | loop _ _ p _ ih =>
    intro n h; cases n with
    | zero => exact h
    | succ n => simp only [Flow.buffered,ih (n := n) h,Bool.or_true]
  | choose _ p q ih _ =>
    intro n h
    cases n with
    | zero => exact h
    | succ n =>
      cases q <;> try exact h
      simp only [Flow.buffered,ih (n := n) h,Bool.true_or]
  | built => intro n _; rfl
  | _ => intro n h; cases n <;> exact h

theorem take_buffered : ∀ {p : Flow} {n : Nat}, (p.take n).buffered = true → p.buffered = true := by
  intro p
  induction p with
  | read _ _ p ih | write _ _ _ p ih | log _ _ p ih | require _ _ p ih | method p ih | arg _ _ p ih | look _ _ p ih | code _ _ _ p ih
  | reply _ _ p ih | alias _ _ p ih | closed _ _ _ p ih | ask _ _ _ p ih | create _ _ _ _ p ih =>
    intro n h; cases n with
    | zero => cases h
    | succ n => exact ih (n := n) h
  | branch _ _ _ p _ _ ih | loop _ _ p _ ih =>
    intro n h; cases n with
    | zero => cases h
    | succ n =>
      simp only [Flow.take,Flow.buffered,Bool.or_eq_true] at h ⊢
      exact h.imp id (ih (n := n))
  | choose _ p q ih _ =>
    intro n h
    cases n with
    | zero => cases h
    | succ n =>
      cases q <;> try cases h
      simp only [Flow.take,Flow.buffered,Bool.or_false] at h ⊢
      exact ih (n := n) h
  | built => intro n _; rfl
  | _ => intro n h; cases n <;> cases h

/-- `follow` up to where `n.1` steps of the first and `n.2` of the second end, and
    `on` is known there. -/
def Match.cuts (m : Match) (n : Nat × Nat) (p : Flow) (pl : Plan) (st : Seen) (q : Flow) (on : Seen) : Bool :=
  ((p.take n.1).still && (q.take n.2).still || (p.drop n.1).deaf && (q.drop n.2).deaf) &&
    follow m (.join on) (p.take n.1) pl st (q.take n.2)

/-- Both flows are a `branch` on one word. -/
def Match.parts (m : Match) (pl : Plan) (st : Seen) : Flow → Flow → Bool
  | .branch i _ _ _,.branch i' _ _ _ => m.like (m.visits pl.size pl.lo st) i i'
  | _,_ => false

/-- What is known where the arms of a `branch` meet. -/
def Match.met (m : Match) (pl : Plan) (st : Seen) : Seen := m.meet (m.visits pl.size pl.lo st) pl.other.size pl.other.lo

/-- Both flows are a loop, and `t` is known in it before the test, or more. -/
def Match.rounds (m : Match) (pl : Plan) (st : Seen) (t : Seen) : Flow → Flow → Bool
  | .loop h _ _,.loop h' _ _ =>
    let st := m.visits pl.size pl.lo st
    m.heads st h h' && (m.both st (ones (m.reach st h.count)) h.i).any fun st => (m.boths h.js st).any fun st =>
      t.under (m.visits (h.test+1-h.i) h.i st)
  | _,_ => false

/-- What is known in a turn of the loop `p`, or after the last. -/
def Match.within (m : Match) (yes : Bool) (t : Seen) : Flow → Seen
  | .loop h _ _ => m.turn yes h t
  | _ => t

/-- The end of a turn of both loops. -/
def Flow.ends : Flow → Flow → Goal
  | .loop h _ _,.loop h' _ _ => .turn h.js h'.js
  | _,_ => .turn [] []

/-- The body of a loop. -/
def Flow.inside : Flow → Flow
  | .loop _ p _ => p
  | p => p

section follows
variable {a b : Entry} {m : Match} {js : Goal} {p : Flow} {pl : Plan} {st : Seen} {q : Flow}

theorem follows_of (h : follow m js p pl st q = true) : m.Follows a b js p st q :=
  fun ha hb hn hn' words _ _ _ _ _ _ _ f ends => follow_ok ha hb hn hn' p words pl st q js _ _ _ _ _ _ h f ends

theorem follows_cut {on : Seen} (n : Nat × Nat) (h : m.cuts n p pl st q on = true)
    (rest : m.Follows a b js (p.drop n.1) on (q.drop n.2)) : m.Follows a b js p st q := by
  intro ha hb hn hn' words cd ex k k' e e' s f ends
  obtain ⟨quiet,h⟩ := Bool.and_eq_true_iff.mp h
  have quiet : ((p.take n.1).still || (p.drop n.1).deaf) = true ∧ ((q.take n.2).still || (q.drop n.2).deaf) = true := by
    simp only [Bool.or_eq_true,Bool.and_eq_true] at quiet ⊢
    exact ⟨quiet.imp (·.1) (·.1),quiet.imp (·.2) (·.2)⟩
  rw [← take_eval _ cd p n.1 ex k quiet.1,← take_eval _ cd q n.2 ex k' quiet.2]
  exact follow_ok ha hb hn hn' _ (fun h => words (take_buffered h)) pl st _ (.join on) ex _ _ e e' s h f fun _ _ s f =>
    rest ha hb hn hn' (fun h => words (drop_buffered h)) cd ex k k' _ _ s f ends

theorem follows_fork (h : m.forks st pl p q = true) (yes : m.Follows a b js (p.onto true) (m.side true p pl st) (q.onto true))
    (no : m.Follows a b js (p.onto false) (m.side false p pl st) (q.onto false)) : m.Follows a b js p st q := by
  cases p <;> try cases h
  cases q <;> try cases h
  intro ha hb hn hn' words cd ex k k' e e' s f ends
  exact choose_matched ha hb h (yes ha hb hn hn' (fun h => words (by simp only [Flow.buffered]; exact Bool.or_eq_true_iff.mpr (.inl h))) cd)
    (no ha hb hn hn' (fun h => words (by simp only [Flow.buffered]; exact Bool.or_eq_true_iff.mpr (.inr h))) cd)
    ex k k' e e' s (f.visits (graphs ha hb cd e e') _ _) ends

theorem follows_meet (h : m.parts pl st p q = true)
    (yes : m.Follows a b (.join (m.met pl st)) (p.arm true) (m.side true p pl st) (q.arm true))
    (no : m.Follows a b (.join (m.met pl st)) (p.arm false) (m.side false p pl st) (q.arm false))
    (rest : m.Follows a b js (p.onto true) (m.met pl st) (q.onto true)) : m.Follows a b js p st q := by
  cases p <;> try cases h
  cases q <;> try cases h
  intro ha hb hn hn' words cd ex k k' e e' s f ends
  simp only [Flow.buffered,Bool.or_eq_true] at words
  exact branch_matched ha hb h (yes ha hb hn hn' (fun h => words (.inl (.inl h))) cd) (no ha hb hn hn' (fun h => words (.inl (.inr h))) cd)
    (rest ha hb hn hn' (fun h => words (.inr h)) cd) ex k k' e e' s (f.visits (graphs ha hb cd e e') _ _) ends

theorem follows_turns {t : Seen} (h : m.rounds pl st t p q = true)
    (turn : m.Follows a b (p.ends q) p.inside (m.within true t p) q.inside)
    (rest : m.Follows a b js (p.onto true) (m.within false t p) (q.onto true)) : m.Follows a b js p st q := by
  cases p <;> try cases h
  cases q <;> try cases h
  intro ha hb hn hn' words cd ex k k' e e' s f ends
  simp only [Flow.buffered,Bool.or_eq_true] at words
  simp only [Match.rounds,Bool.and_eq_true,Option.any_eq_true] at h
  obtain ⟨heads,st1,o1,st2,o2,u⟩ := h
  exact loop_matched ha hb hn hn' heads o1 o2 (fun _ _ h => h.under u) (turn ha hb hn hn' (fun h => words (.inl h)) cd)
    (rest ha hb hn hn' (fun h => words (.inr h)) cd) ex k k' e e' s (f.visits (graphs ha hb cd e e') _ _) ends

end follows

/-- A long arithmetic interval before a single step can be visited in
    several declarations. No step can skip a visit or change the state
    passed to the continuation. -/
def Plan.remaining : Plan → Plan
  | .step _ _ skip next other => .step 0 0 skip next other
  | .done => .done

def Flow.visitsFirst : Flow → Bool
  | .method _ | .pass | .relay _ => false
  | _ => true

theorem follows_visited (a b : Entry) (m : Match) (js : Goal) (p : Flow) (pl : Plan)
    (st u : Seen) (q : Flow) (first : p.visitsFirst = true)
    (v : m.visits pl.size pl.lo st = u)
    (h : follow m js p pl.remaining u q = true) :
    m.Follows a b js p st q := by
  apply follows_of (pl := pl)
  have ev : m.visits pl.remaining.size pl.remaining.lo u = m.visits pl.size pl.lo st := by
    rw [v]
    cases pl <;> rfl
  have en : pl.remaining.next = pl.next := by cases pl <;> rfl
  have eo : pl.remaining.other = pl.other := by cases pl <;> rfl
  have es : pl.remaining.skip = pl.skip := by cases pl <;> rfl
  cases p <;> first | contradiction | simpa only [follow,Match.remaining,ev,en,eo,es] using h

theorem body_of_check (m : Match) (arity : Nat) (a b : Entry) (t : Tidy)
    (ok : m.bodyCheck arity a b t = true) : m.BodyFollows arity a b := by
  simp only [Match.bodyCheck,Bool.and_eq_true,decide_eq_true_eq,Option.any_eq_true] at ok
  obtain ⟨same,st,params,h⟩ := ok
  exact ⟨same,st,params,follows_of h⟩

def Match.parameters (m : Match) (arity : Nat) (st : Seen) : Bool :=
  let js := List.range arity
  decide (js.map m.at_ = js) && (m.boths js {}).any (fun s => st.under s)

theorem body_of_parts (m : Match) (arity : Nat) (a b : Entry) (st : Seen)
    (ok : m.parameters arity st = true) (h : m.Follows a b (.turn [] []) a.body st b.body) :
    m.BodyFollows arity a b := by
  simp only [Match.parameters,Bool.and_eq_true,decide_eq_true_eq,Option.any_eq_true] at ok
  obtain ⟨same,s,params,le⟩ := ok
  refine ⟨same,s,params,?_⟩
  intro ha hb hn hn' words cd ex k k' e e' own f ends
  exact h ha hb hn hn' words cd ex k k' e e' own (f.under le) ends

theorem same_follow {a b : Entry} (m : Match) (_ : Tidy) (fits : m.fits a b = true)
    (h : m.Follows a b (.turn [] []) a.body {} b.body) : b.Same a := by
  intro image args
  simp only [Match.fits,Bool.and_eq_true] at fits
  obtain ⟨⟨⟨⟨⟨⟨ga,gb⟩,ta⟩,tb⟩,na⟩,nb⟩,w⟩ := fits
  funext cd s
  exact (h ⟨ga,ta⟩ ⟨gb,tb⟩ na nb (worded_ok ⟨ga,ta⟩ ⟨gb,tb⟩ w) cd _ _ _ _ _ s Fits.start fun _ _ _ _ => rfl).symm

/-! ### An arm

`strides` goes one step along a flow as `checkFrom` does: with what is known
and the state, checking what lies beside the way. The two ways of a `choose`
go on for themselves. `yes` says along which, and the other is beside it. -/

def Flow.walkNext (yes : Bool) : Flow → Flow
  | .closed pc _ _ p => afterClosed pc p
  | p => p.onto yes

def Flow.past : List Bool → Flow → Flow
  | [],p => p
  | d::ds,p => (p.walkNext d).past ds

abbrev Spot := List Nat × CState

/-- The state after the instruction that takes the bytes. -/
def Out.leads (g : Nodes) (w : Witness) (code : List Nat) (lies : Tag → Tag → Bool) (near : Nat → Bool) (s : CState) : Out → Option CState
  | .ret | .revert => none
  | .log topics => some ⟨s.pc+1,drop (topics.length+2) s.tags,s.mem⟩
  | .hash j => let r := w.atN j; some ⟨s.pc+1,.is r :: drop 2 s.tags,remember (live r) s.mem⟩
  | .ask q j => dial g w code s.pc s.tags s.mem q j near lies
  | .close => some s

/-- And with the words before the bytes. -/
def Front.leads (g : Nodes) (w : Witness) (code : List Nat) (base : Nat) (go : CState → Option CState) (over : Option (Nat × Nat))
    (f : Front) (stop size : Nat) (near : Nat → Bool) (o : Out) (s : CState) : Option CState :=
  if o = .close then shut s else
  match over with
  | none => (o.leads g w code (atLit (f.lead.lies g w base stop size s)) near s).bind shut
  | some (end_,n) => (fronts g w code base go end_ 0 n (f.lead.words.zip f.places).reverse s).bind fun t =>
      (o.leads g w code (fun a l => operands g w [a,l] [f.off,size]) near t).bind shut

/-- Where the steps of an open region lead, by one way. `strides` checks it. -/
def Grow.leads (g : Nodes) (w : Witness) (code : List Nat) (base : Nat) (o : Way) (closing : Bool) :
    Grow → (List Nat → Stop → Nat → CState → Option Spot) → Stand → List Nat → Stop → CState → Option Spot
  | .done size,fin,_,fs,stop,s =>
      -- Closing a table consumes no code. The next span belongs to its caller.
      if closing then (fin fs stop size s).or ((o.go s).bind (fin fs stop size)) else ((o.go s).bind (fin fs stop size)).or (fin fs stop size s)
  | .read q j p,fin,up,fs,stop,s => ((o.go s).bind fun t => loadB g w stop code base fs t q j).bind
      (leads g w code base o closing p fin up (readFacts g q j fs) stop)
  | .look q j p,fin,up,fs,stop,s => ((o.go s).bind fun t => lookB g w stop code t q j).bind
      (leads g w code base o closing p fin up (kept g [j] fs) stop)
  | .said off j p,fin,up,fs,stop,s => ((o.go s).bind fun t => sayB g w stop code base t off j).bind
      (leads g w code base o closing p fin up (kept g [j] fs) stop)
  | .require i _ p,fin,up,fs,stop,s => ((o.go s).bind (DAG.fork g w code · i)).bind fun x =>
      leads g w code base o closing p fin up (learnt g true i fs) stop x.1
  | .fork i a b,fin,up,fs,stop,s => ((o.go s).bind (DAG.fork g w code · i)).bind fun x =>
      (leads g w code base o closing a fin up (learnt g true i fs) stop x.1).or
        (leads g w code base o closing b fin up (learnt g false i fs) stop x.2)
  | .put x stop' p,fin,up,fs,stop,s => ((o.go s).bind (putWord g w code base stop.top stop' x 0)).bind
      (leads g w code base o closing p fin up fs {stop with top := stop'})
  | .under x stop' p,fin,up,fs,stop,s => stop.low.bind fun l => ((o.go s).bind (putUnder g w code base l stop' x)).bind
      (leads g w code base o closing p fin up fs {stop with low := some stop'})
  | .write temp x y p,fin,up,fs,stop,s => ((o.go s).bind (store g w code · temp x y)).bind
      (leads g w code base o closing p fin up fs stop)
  | .peek _ _ _ a j p,fin,up,fs,stop,s => ((o.go s).bind (peekAt g w stop code a j)).bind
      (leads g w code base o closing p fin up (kept g [j] fs) stop)
  | .poke _ _ _ a x p,fin,up,fs,stop,s => ((o.go s).bind (pokeAt g w code base a x 0)).bind (leads g w code base o closing p fin up fs stop)
  | .bytes off len last stop' p,fin,up,fs,stop,s => ((o.go s).bind (putBytes g w code base stop.top stop' off len last)).bind
      (leads g w code base o closing p fin up fs {stop with top := stop'})
  | .raw off len stop' p,fin,up,fs,stop,s => ((o.go s).bind (putRaw g w code base stop.top stop' off len 0 0)).bind
      (leads g w code base o closing p fin up fs {stop with top := stop'})
  | .loop h at_ pace body rest,fin,up,fs,stop,s =>
      match zeroLoop g w code base o h at_ pace body up fs stop 0 s with
      | some t => leads g w code base o closing rest fin up (filledFacts g h fs) {stop with top := at_} t
      | none => ((o.go s).bind o.join).bind fun j => ((o.go j).bind (DAG.loopFork g w code · h.test)).bind fun x =>
        leads g w code base o closing rest fin up (tallied g h (kept g h.ids fs)) {stop with top := at_, low := stop.low.map h.heir} x.2
  | .part n x y stop' p,fin,up,fs,stop,s => ((o.go s).bind (putPart g w code base stop.top stop' n x y 0)).bind
      (leads g w code base o closing p fin up fs {stop with top := stop'})
  | .reply full len last stop' p,fin,up,fs,stop,s => ((o.go s).bind (putReply g w code base stop.top stop' full len last)).bind
      (leads g w code base o closing p fin up fs {stop with top := stop'})
  | .built start n wide b f out p,fin,up,fs,stop,s =>
      if wide.isNone && f.across then
        leads g w code base o (decide (out = .close)) b (fun fs' stop' size r =>
          (f.leads g w code base o.go up.over stop'.top size (elem · fs') out r).bind fun r =>
            leads g w code base o closing p fin up (kept g out.binds fs') stop r) up fs stop s
      else
      let inner := match wide with
        | none => up.above stop.top n 0
        | some w => {over := some (w.roof,n), most := 0}
      -- Opening the nested region only forgets memory. Its first step
      -- advances the layout, just as in Grow.check.
      leads g w code base o (decide (out = .close)) b (fun fs' stop' size r =>
        (f.leads g w code base o.go inner.over stop'.top size (elem · fs') out r).bind fun r =>
          (match wide with | none => some stop | some _ => stop'.low.map (↑·)).bind fun on =>
            leads g w code base o closing p fin up (kept g out.binds fs') on r)
        inner fs {top := start, low := wide.map fun _ => stop.top} {s with mem := remember flat s.mem}
  | .take f size out p,fin,up,fs,stop,s => do
      let t ← o.go s
      let (last,origin) ← up.range stop f.span.1 f.span.2
      let r ← if f.span == (0,0) then f.leads g w code base o.go origin last size (elem · fs) out t
        else do
          let (end_,u) ← up.finish stop g w code base o.go f last t
          (out.leads g w code (f.sliceAt g w base end_ size u origin) (elem · fs) u).bind shut
      leads g w code base o closing p fin up (kept g out.binds fs) stop r
  | .clear stop' p,fin,up,fs,stop,s => leads g w code base o closing p fin up fs {stop with top := stop'} {s with mem := remember flat s.mem}
  | .next _ _,_,_,_,_,_ | .leave _ _,_,_,_,_,_ | .relay _,_,_,_,_,_ => none

variable (arms : Option (List Arm)) (g : Nodes) (w : Witness) (l : Layout) (code : List Nat)

def stridesAt (atPc : Option CState) (goal : Option CState) (past : Option (Nat × CState)) (yes : Bool) : Flow → List Nat → CState → List Spot
  | .require i data _,fs,_ => ((atPc.bind fun t => fork g w code t i).bind fun x =>
      cond ((l.next w code x.2).any fun r => reverts w code r data) (some (learn (bare g) 16 true i fs,x.1)) none).toList
  | .choose i a b,fs,_ => ((atPc.bind fun t => fork g w code t i).bind fun x =>
      cond yes
        (cond (checkIn arms g w l code b (learn (bare g) 16 false i fs) x.2 goal past) (some (learn (bare g) 16 true i fs,x.1)) none)
        (cond (checkIn arms g w l code a (learn (bare g) 16 true i fs) x.1 goal past) (some (learn (bare g) 16 false i fs,x.2)) none)).toList
  | .read q j _,fs,_ => ((atPc.bind fun t => reads g w code t fs q j).map fun t =>
      (cond q.narrow (address (bare g) j (kept g [j] fs)) (kept g [j] fs),t)).toList
  | .write temp x y _,fs,_ => ((atPc.bind fun t => store g w code t temp x y).map fun t => (fs,t)).toList
  | .log d ts _,fs,_ => ((atPc.bind fun t => record g w code t d ts).map fun t => (fs,t)).toList
  | .branch i a b p,fs,_ => (atPc.bind fun t => (fork g w code t i).bind fun x => (l.join t).bind fun j =>
      cond (((a.still && b.still) || p.deaf) && checkFrom arms g w l code a (learn (bare g) 16 true i fs) x.1 (some j) &&
          checkFrom arms g w l code b (learn (bare g) 16 false i fs) x.2 (some j))
        (some (kept g (a.binds ++ b.binds) fs,j)) none).toList
  | .arg i j _,fs,_ => ((atPc.bind fun t => arg w code t l.image i j).map fun t => (kept g [j] fs,t)).toList
  | .closed pc xs j p,fs,_ => ((atPc.bind fun t => callStep g w code t pc xs j p).map
      fun (ids,t) => (kept g ids fs,t)).toList
  | .ask q x j _,fs,_ =>
    ((atPc.bind fun t => ask g w code t q x j (elem · fs)).map fun t => (kept g [j] fs,t)).toList
  | .create a salt x j _,fs,_ =>
    ((atPc.bind fun t => make g w code l.image t a salt x j).map fun t => (address (bare g) j (kept g [j] fs),t)).toList
  | .look q j _,fs,_ => ((atPc.bind fun t => look g w code t q j).map fun t => (kept g [j] fs,t)).toList
  | .code a off js _,fs,_ => ((atPc.bind fun t => codeCopy g w code t a off js).map fun t => (kept g js fs,t)).toList
  | .reply off j _,fs,_ => ((atPc.bind fun t => copy g w code t off j).map fun t => (kept g [j] fs,t)).toList
  | .loop h body rest,fs,_ => (atPc.bind fun t => (l.join t).bind fun j =>
      cond (headOk g w h body.binds t j && (body.still || (body.deaf && rest.deaf)))
        ((l.next w code j).bind fun u => (loopFork g w code u h.test).bind fun x =>
          cond ((h.flag.isNone || unbound w h.js body.binds x.2) &&
              checkIn arms g w l code body (kept g h.ids fs) x.1 (some (turned w h j)) (h.flag.map (·,x.2)))
            (some (kept g h.ids fs,x.2)) none) none).toList
  | .alias y j _,fs,s =>
    ((rename g w s y j) ++ atPc.toList.flatMap fun t => rename g w t y j).map fun t => (kept g [j] fs,t)
  | .built base start b xs o p,fs,s =>
    ((begin g base start s).bind fun t => b.leads g w code base (l.way w code base) (decide (o = .close)) (fun fs stop size t =>
      ((o.leads g w code (atLit (xs.lies g w base stop size t)) (elem · fs) t).bind shut).map fun r => (kept g o.binds fs,r)) {most := 0} fs start t).toList.filter fun x =>
        (b.still || !o.still || p.deaf) && builtOk g w l code base start b xs o fs s fun fs r => decide ((fs,r) = x)
  | _,_,_ => []

def strides (goal : Option CState) (past : Option (Nat × CState)) (yes : Bool) (p : Flow) (fs : List Nat) (s : CState) :=
  stridesAt arms g w l code (l.next w code s) goal past yes p fs s

variable {arms g w l code}

theorem Out.check_mono {g w code lies near s o} {go go' : CState → Bool} (h : ∀ r, go r = true → go' r = true)
    (ok : Out.check g w code lies near s go o = true) : Out.check g w code lies near s go' o = true := by
  unfold Out.check at ok ⊢
  split at ok
  · exact ok
  · exact ok
  · obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp ok; exact Bool.and_eq_true_iff.mpr ⟨a,h _ b⟩
  · obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp ok; exact Bool.and_eq_true_iff.mpr ⟨a,h _ b⟩
  · obtain ⟨t,a,b⟩ := Option.any_eq_true _ _ |>.mp ok; exact Option.any_eq_true _ _ |>.mpr ⟨t,a,h _ b⟩
  · exact h _ ok
  · contradiction

theorem Front.hand_mono {g w code base go over cap f stop size near o s} {next next' : CState → Bool} (h : ∀ r, next r = true → next' r = true)
    (ok : Front.hand g w code base go over cap f stop size near o next s = true) : Front.hand g w code base go over cap f stop size near o next' s = true := by
  have after (r) (c : (shut r).any next = true) : (shut r).any next' = true := by
    obtain ⟨u,hu,c⟩ := Option.any_eq_true _ _ |>.mp c
    exact Option.any_eq_true _ _ |>.mpr ⟨u,hu,h _ c⟩
  unfold Front.hand at ok ⊢
  dsimp only at ok ⊢
  by_cases close : o = .close <;> simp only [close,ite_true,ite_false] at ok ⊢
  · exact after s ok
  split at ok
  · obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp ok
    exact Bool.and_eq_true_iff.mpr ⟨a,Out.check_mono after b⟩
  · obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨t,ht,b⟩ := Option.any_eq_true _ _ |>.mp b
    exact Bool.and_eq_true_iff.mpr ⟨a,Option.any_eq_true _ _ |>.mpr ⟨t,ht,Out.check_mono after b⟩⟩

theorem Grow.check_mono {g w code base o} : ∀ (p : Grow) {fin fin' : List Nat → Stop → Nat → CState → Bool}
    (_ : ∀ fs stop size t, fin fs stop size t = true → fin' fs stop size t = true) up fs stop B s turn,
    Grow.check g w code base o p fin up fs stop B s turn = true → Grow.check g w code base o p fin' up fs stop B s turn = true := by
  intro p
  induction p with
  | done size =>
    intro _ _ h up fs stop B s turn c
    simp only [Grow.check,Bool.and_eq_true,Bool.or_eq_true,Option.any_eq_true] at c ⊢
    exact ⟨c.1,c.2.imp (·.imp fun _ x => ⟨x.1,h _ _ _ _ x.2⟩) (h _ _ _ _)⟩
  | read q j p ih | look q j p ih | said q j p ih =>
    intro _ _ h up fs stop B s turn c
    simp only [Grow.check,Bool.and_eq_true,Option.any_eq_true] at c ⊢
    exact ⟨c.1,c.2.imp fun _ x => ⟨x.1,ih h _ _ _ _ _ _ x.2⟩⟩
  | require i d p ih =>
    intro _ _ h up fs stop B s turn c
    simp only [Grow.check,Option.any_eq_true,Bool.and_eq_true] at c ⊢
    exact c.imp fun _ x => ⟨x.1,x.2.imp fun _ y => ⟨y.1,y.2.1,ih h _ _ _ _ _ _ y.2.2⟩⟩
  | fork i a b iha ihb =>
    intro _ _ h up fs stop B s turn c
    simp only [Grow.check,Option.any_eq_true,Bool.and_eq_true] at c ⊢
    exact c.imp fun _ x => ⟨x.1,x.2.imp fun _ y => ⟨y.1,iha h _ _ _ _ _ _ y.2.1,ihb h _ _ _ _ _ _ y.2.2⟩⟩
  | write _ _ _ p ih =>
    intro _ _ h up fs stop B s turn c
    simp only [Grow.check,Option.any_eq_true] at c ⊢
    exact c.imp fun _ x => ⟨x.1,ih h _ _ _ _ _ _ x.2⟩
  | put x stop p ih | peek _ i n a j p ih | poke _ i n a x p ih | bytes off len last stop p ih | raw off len stop p ih | part n x y stop p ih | reply full len last stop p ih =>
    intro _ _ h up fs stop B s turn c
    simp only [Grow.check,Option.any_eq_true,Bool.and_eq_true] at c ⊢
    exact ⟨c.1,c.2.imp fun _ x => ⟨x.1,ih h _ _ _ _ _ _ x.2⟩⟩
  | under x stop' p ih =>
    intro _ _ h up fs stop B s turn c
    obtain ⟨top,_ | l,n | _⟩ := stop <;> try cases c
    simp only [Grow.check,Option.any_eq_true,Bool.and_eq_true] at c ⊢
    exact ⟨c.1,c.2.imp fun _ x => ⟨x.1,ih h _ _ _ _ _ _ x.2⟩⟩
  | loop hd at_ pace a b _ ihb =>
    intro _ _ h up fs stop B s turn c
    simp only [Grow.check,Bool.or_eq_true,Option.any_eq_true,Bool.and_eq_true] at c ⊢
    rcases c with c | c
    · exact .inl (c.imp fun _ x => ⟨x.1,ihb h _ _ _ _ _ _ x.2⟩)
    right
    exact ⟨c.1,c.2.imp fun _ r => ⟨r.1,r.2.imp fun _ x => ⟨x.1,x.2.imp fun _ y => ⟨y.1,y.2.1,y.2.2.imp fun _ z => ⟨z.1,z.2.imp fun _ u =>
      ⟨u.1,u.2.1,ihb h _ _ _ _ _ _ u.2.2⟩⟩⟩⟩⟩⟩
  | built start n wide b f out p ihb ihp =>
    intro _ _ h up fs stop B s turn c
    cases wide <;> simp only [Grow.check,Bool.and_eq_true] at c ⊢
    · cases ha : f.across <;> simp only [ha,Bool.false_eq_true,ite_false,ite_true,Bool.and_eq_true] at c ⊢ <;>
        exact ⟨c.1,ihb (fun _ _ _ _ c => Front.hand_mono (fun _ c => ihp h _ _ _ _ _ _ c) c) _ _ _ _ _ _ c.2⟩
    · refine ⟨c.1,ihb (fun _ _ _ _ c => ?_) _ _ _ _ _ _ c.2⟩
      simp only [Option.any_eq_true,Bool.and_eq_true] at c ⊢
      exact c.imp fun _ x => ⟨x.1,x.2.1,Front.hand_mono (fun _ c => ihp h _ _ _ _ _ _ c) x.2.2⟩
  | take f size out p ih =>
    intro _ _ h up fs stop B s turn c
    simp only [Grow.check,Option.any_eq_true,Bool.and_eq_true] at c ⊢
    refine ⟨c.1,c.2.imp fun _ x => ⟨x.1,?_⟩⟩
    by_cases eq : f.span = (0,0) <;> simp only [beq_iff_eq,eq,ite_true,ite_false,Option.any_eq_true,Bool.and_eq_true] at x ⊢
    · exact ⟨x.2.1,Front.hand_mono (fun _ c => ih h _ _ _ _ _ _ c) x.2.2⟩
    · refine x.2.imp fun _ y => ⟨y.1,y.2.imp fun _ z => ⟨z.1,Out.check_mono (fun r c => ?_) z.2⟩⟩
      simp only [Option.any_eq_true] at c ⊢
      exact c.imp fun _ z => ⟨z.1,ih h _ _ _ _ _ _ z.2⟩
  | clear stop p ih =>
    intro _ _ h up fs _ B s turn c
    simp only [Grow.check,Bool.and_eq_true] at c ⊢
    exact ⟨c.1,ih h _ _ _ _ _ _ c.2⟩
  | next js ys | leave js ys | relay ok => intro _ _ _ up fs stop B s turn c; exact c

theorem builtOk_mono {g w l code base start b xs o fs s} {go go' : List Nat → CState → Bool}
    (h : ∀ fs r, go fs r = true → go' fs r = true) (ok : builtOk g w l code base start b xs o fs s go = true) :
    builtOk g w l code base start b xs o fs s go' = true := by
  simp only [builtOk,Option.any_eq_true,Bool.and_eq_true] at ok ⊢
  refine ⟨ok.1,ok.2.imp fun _ x => ⟨x.1,Grow.check_mono _ (fun _ _ _ _ c => Out.check_mono (fun r c => ?_) c) _ _ _ _ _ _ x.2⟩⟩
  obtain ⟨u,hu,c⟩ := Option.any_eq_true _ _ |>.mp c
  exact Option.any_eq_true _ _ |>.mpr ⟨u,hu,h _ _ c⟩

theorem strides_ok {goal past yes} : ∀ {p : Flow} {fs s x}, x ∈ strides arms g w l code goal past yes p fs s →
    checkIn arms g w l code (p.walkNext yes) x.1 x.2 goal past = true → checkIn arms g w l code p fs s goal past = true := by
  have one {α} {o : Option α} {x : α} (h : x ∈ o.toList) : o = some x := Option.mem_toList.mp h
  have ends {α} {b : Bool} {x y : α} (h : cond b (some x) none = some y) : b = true ∧ x = y := by
    cases b <;> cases h; exact ⟨rfl,rfl⟩
  intro p fs s x h next
  cases p with
  | require i data p =>
    obtain ⟨⟨u,v⟩,hf,h⟩ := Option.bind_eq_some_iff.mp (one h)
    obtain ⟨t,hs,hf⟩ := Option.bind_eq_some_iff.mp hf
    obtain ⟨hr,rfl⟩ := ends h
    simp only [checkIn,hs,hf,Option.any_some,hr,Bool.true_and]
    exact next
  | choose i a b =>
    obtain ⟨⟨u,v⟩,hf,h⟩ := Option.bind_eq_some_iff.mp (one h)
    obtain ⟨t,hs,hf⟩ := Option.bind_eq_some_iff.mp hf
    cases yes
    · obtain ⟨ha,rfl⟩ := ends h
      simp only [checkIn,hs,hf,Option.any_some,ha,Bool.true_and]
      exact next
    · obtain ⟨hb,rfl⟩ := ends h
      simp only [checkIn,hs,hf,Option.any_some,hb,Bool.and_true]
      exact next
  | branch i a b p =>
    obtain ⟨t,hs,h⟩ := Option.bind_eq_some_iff.mp (one h)
    obtain ⟨⟨u,v⟩,hf,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨j,hj,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨ok,rfl⟩ := ends h
    unfold checkFrom at ok
    simp only [Bool.and_eq_true] at ok
    simp only [checkIn,hs,hf,hj,Option.any_some,ok.1.1,ok.1.2,ok.2,Bool.true_and]
    exact next
  | loop h' body rest =>
    obtain ⟨t,hs,h⟩ := Option.bind_eq_some_iff.mp (one h)
    obtain ⟨j,hj,h⟩ := Option.bind_eq_some_iff.mp h
    cases ok : headOk g w h' body.binds t j && (body.still || (body.deaf && rest.deaf)) <;> rw [ok] at h
    · cases h
    obtain ⟨u,hu,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨a,b⟩,hf,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨hb,rfl⟩ := ends h
    obtain ⟨free,hb⟩ := Bool.and_eq_true_iff.mp hb
    simp only [checkIn,hs,hj,hu,hf,Option.any_some,ok,free,hb,Bool.true_and,Bool.or_eq_true]
    exact .inl next
  | alias y j p =>
    obtain ⟨t,mem,rfl⟩ := List.mem_map.mp h
    simp only [checkIn,Bool.or_eq_true,List.any_eq_true,Option.any_eq_true]
    rcases List.mem_append.mp mem with mem | mem
    · exact .inl ⟨t,mem,next⟩
    · obtain ⟨u,hu,mem⟩ := List.mem_flatMap.mp mem
      exact .inr ⟨u,one hu,t,mem,next⟩
  | built base start b xs o p =>
    obtain ⟨_,ok⟩ := List.mem_filter.mp h
    simp only [checkIn,Bool.and_eq_true] at ok ⊢
    refine ⟨ok.1,builtOk_mono (fun fs r eq => ?_) ok.2⟩
    cases of_decide_eq_true eq
    exact next
  | closed pc xs j p =>
    obtain ⟨⟨ids,t⟩,ht,rfl⟩ := Option.map_eq_some_iff.mp (one h)
    simp only [checkIn,ht,Option.any_some]
    split
    · exact next
    · rename_i miss
      cases pc with
      | words | slice => exact next
      | probe =>
        simp only [Flow.walkNext,afterClosed,Flow.projected] at next
        split at next
        · exact absurd rfl (miss _ _ _ _ _ _ _ rfl)
        · exact next
  | read | write | log | arg | ask | create | look | code | reply =>
    obtain ⟨t,ht,rfl⟩ := Option.map_eq_some_iff.mp (one h)
    simp only [checkIn,ht,Option.any_some]
    exact next
  | _ => cases h

variable (arms g w l code)

/-- Where the steps `ds` can lead. It is one place but where a word has two
    slots. -/
def walks (goal : Option CState) (past : Option (Nat × CState)) : List Bool → Flow → List Nat → CState → List Spot
  | [],_,fs,s => [(fs,s)]
  | d::ds,p,fs,s => (strides arms g w l code goal past d p fs s).flatMap fun x => walks goal past ds (p.walkNext d) x.1 x.2

def walked (goal : Option CState) (past : Option (Nat × CState)) (ds : List Bool) (p : Flow) (fs : List Nat) (s : CState) (x : Spot) : Bool :=
  (walks arms g w l code goal past ds p fs s).any fun y => decide (y = x)

/-- The two ways of a `choose`, each to be checked by itself. -/
def forked (p : Flow) (fs : List Nat) (s : CState) (x y : Spot) : Bool :=
  match p with
  | .choose i _ _ => decide ((l.next w code s).bind (fork g w code · i) = some (x.2,y.2) ∧
      learn (bare g) 16 true i fs = x.1 ∧ learn (bare g) 16 false i fs = y.1)
  | _ => false

/-- The arms of a `branch` and what follows where they meet, each to be
    checked by itself. -/
def meets (p : Flow) (fs : List Nat) (s : CState) (x y z : Spot) : Bool :=
  match p with
  | .branch i a b p => decide ((l.next w code s).bind (fun t => (fork g w code t i).bind fun u =>
        (l.join t).map fun j => (u,j)) = some ((x.2,y.2),z.2) ∧
      learn (bare g) 16 true i fs = x.1 ∧ learn (bare g) 16 false i fs = y.1 ∧ kept g (a.binds ++ b.binds) fs = z.1) &&
    ((a.still && b.still) || p.deaf)
  | _ => false

/-- What `checkIn` gets as `past` in a turn of the loop `p`, which ends in `b`. -/
def Flow.leaves (p : Flow) (b : CState) : Option (Nat × CState) :=
  match p with
  | .loop h _ _ => h.flag.map (·,b)
  | _ => none

/-- A turn of a loop, which goes from `x` to `back`, and what follows the loop
    from `y` on, each to be checked by itself. -/
def turns (p : Flow) (fs : List Nat) (s : CState) (x y : Spot) (back : CState) : Bool :=
  match p with
  | .loop h body rest => (body.still || (body.deaf && rest.deaf)) && (h.flag.isNone || unbound w h.js body.binds y.2) &&
      decide (kept g h.ids fs = x.1 ∧ kept g h.ids fs = y.1) && (l.next w code s).any fun t => (l.join t).any fun j =>
        headOk g w h body.binds t j && decide (turned w h j = back ∧ (l.next w code j).bind (loopFork g w code · h.test) = some (x.2,y.2))
  | _ => false

variable {arms g w l code}

theorem turns_ok {goal past} {p : Flow} {fs s} {x y : Spot} {back} (h : turns g w l code p fs s x y back = true)
    (turn : checkIn arms g w l code p.inside x.1 x.2 (some back) (p.leaves y.2) = true)
    (rest : checkIn arms g w l code (p.onto true) y.1 y.2 goal past = true) : checkIn arms g w l code p fs s goal past = true := by
  cases p <;> try cases h
  obtain ⟨h,go⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨h,known⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨still,free⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨hx,hy⟩ := of_decide_eq_true known
  obtain ⟨t,hs,go⟩ := Option.any_eq_true _ _ |>.mp go
  obtain ⟨j,hj,go⟩ := Option.any_eq_true _ _ |>.mp go
  obtain ⟨head,go⟩ := Bool.and_eq_true_iff.mp go
  obtain ⟨eq,go⟩ := of_decide_eq_true go
  obtain ⟨u,hu,hf⟩ := Option.bind_eq_some_iff.mp go
  subst eq
  rw [← hx] at turn
  rw [← hy] at rest
  simp only [checkIn,hs,hj,hu,hf,Option.any_some]
  apply Bool.or_eq_true_iff.mpr
  left
  simp only [Bool.and_eq_true]
  exact ⟨⟨head,still⟩,⟨free,turn⟩,rest⟩

theorem meets_ok {goal past} {p : Flow} {fs s} {x y z : Spot} (h : meets g w l code p fs s x y z = true)
    (yes : checkFrom arms g w l code (p.arm true) x.1 x.2 (some z.2) = true)
    (no : checkFrom arms g w l code (p.arm false) y.1 y.2 (some z.2) = true)
    (rest : checkIn arms g w l code (p.onto true) z.1 z.2 goal past = true) : checkIn arms g w l code p fs s goal past = true := by
  cases p <;> try cases h
  obtain ⟨h,ok⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨hf,hx,hy,hz⟩ := of_decide_eq_true h
  obtain ⟨t,hs,hf⟩ := Option.bind_eq_some_iff.mp hf
  obtain ⟨u,hf,hj⟩ := Option.bind_eq_some_iff.mp hf
  obtain ⟨j,hj,eq⟩ := Option.map_eq_some_iff.mp hj
  cases eq
  simp only [checkIn,hs,hf,hj,hx,hy,hz,Option.any_some,Bool.and_eq_true]
  exact ⟨ok,⟨yes,no⟩,rest⟩

/-- Assemble the stock checks of one long span and discharge its effect separately. -/
theorem series_step {x code last n u v t} (h : portionAt x code strideSize u = some v)
    (rest : series x code last n v = some t) : series x code last (n+1) u = some t :=
  Option.bind_eq_some_iff.mpr ⟨v,h,rest⟩

theorem direct_next {l : Layout} {w : Witness} {code s b t}
    (hb : l.spans.get (l.key s) = some b)
    (run : series w.graph code (b.steps % strideSize) (b.steps / strideSize) (s,b.witness) = some t)
    (stop : l.sites.get t.pc ≠ some 0) : l.next w code s = some t := by
  change l.along w code (hops-1+1) s = some t
  rw [Layout.along,hb,Option.bind_some,replay,run,Option.bind_some]
  split <;> first | rfl | contradiction

theorem stride_at {goal past d p fs s t} {x : Spot}
    (next : l.next w code s = some t)
    (h : (stridesAt arms g w l code (some t) goal past d p fs s).any (fun y => decide (y = x)) = true)
    (rest : checkIn arms g w l code (p.walkNext d) x.1 x.2 goal past = true) :
    checkIn arms g w l code p fs s goal past = true := by
  obtain ⟨y,mem,eq⟩ := List.any_eq_true.mp h
  cases of_decide_eq_true eq
  apply strides_ok (yes := d) (x := x) _ rest
  rwa [strides,next]

/-- The steps lead to `x`, and the check goes on from there. -/
theorem walked_ok {goal past} {ds : List Bool} {p : Flow} {fs s} {x : Spot} (h : walked arms g w l code goal past ds p fs s x = true)
    (rest : checkIn arms g w l code (p.past ds) x.1 x.2 goal past = true) : checkIn arms g w l code p fs s goal past = true := by
  obtain ⟨y,mem,eq⟩ := List.any_eq_true.mp h
  cases of_decide_eq_true eq
  clear h eq
  induction ds generalizing p fs s with
  | nil => cases List.mem_singleton.mp mem; exact rest
  | cons d ds ih =>
    obtain ⟨z,hz,mem⟩ := List.mem_flatMap.mp mem
    exact strides_ok hz (ih rest mem)

theorem forked_ok {goal past} {p : Flow} {fs s} {x y : Spot} (h : forked g w l code p fs s x y = true)
    (yes : checkIn arms g w l code (p.onto true) x.1 x.2 goal past = true)
    (no : checkIn arms g w l code (p.onto false) y.1 y.2 goal past = true) : checkIn arms g w l code p fs s goal past = true := by
  cases p <;> try cases h
  obtain ⟨hf,hx,hy⟩ := of_decide_eq_true h
  obtain ⟨t,hs,hf⟩ := Option.bind_eq_some_iff.mp hf
  simp only [checkIn,hs,hf,hx,hy,Option.any_some,Bool.and_eq_true]
  exact ⟨yes,no⟩

/-! ### An open region

The same for the steps that fill a region. What takes the bytes is `closing`,
and the check of the flow goes on from where that leads. -/

/-- What `Grow.check` knows at a step. -/
structure Stage where
  fs : List Nat
  stop : Stop
  most : Nat
  s : CState
  deriving DecidableEq

/-- What follows a step, as `Flow.onto`. -/
def Grow.onto (yes : Bool) : Grow → Grow
  | .write _ _ _ p | .read _ _ p | .look _ _ p | .said _ _ p | .require _ _ p | .put _ _ p | .under _ _ p | .bytes _ _ _ _ p | .raw _ _ _ p | .part _ _ _ _ p
  | .peek _ _ _ _ _ p | .poke _ _ _ _ _ p | .reply _ _ _ _ p | .clear _ p | .loop _ _ _ _ p => p
  | .fork _ a b => cond yes a b
  | p => p

def Grow.along : List Bool → Grow → Grow
  | [],p => p
  | d::ds,p => (p.onto d).along ds

def Grow.inside : Grow → Grow
  | .loop _ _ _ p _ => p
  | p => p

/-- A turn does not hand its bytes over. -/
def nowhere : List Nat → Stop → Nat → CState → Bool := fun _ _ _ _ => false

section grows
variable (g : Nodes) (w : Witness) (l : Layout) (code : List Nat) (base : Nat)

def grows (fin : List Nat → Stop → Nat → CState → Bool) (up : Stand) (turn : Option Turn) (p : Grow) (x : Stage) : Bool :=
  p.check g w code base (l.way w code base) fin up x.fs x.stop x.most x.s turn

/-- The two ways of a `fork`. -/
def Grow.ways : Grow → Stage → Option (Stage × Stage)
  | .fork i _ _,x => ((l.way w code base).go x.s).bind fun t => (DAG.fork g w code t i).map fun u =>
      ({x with fs := learnt g true i x.fs, s := u.1},{x with fs := learnt g false i x.fs, s := u.2})
  | _,_ => none

/-- The two incoming instruction spans and the test can be checked
    independently of the invariants carried around a buffer loop. -/
def Grow.testAt (g : Nodes) (w : Witness) (code : List Nat) (u : CState) : Grow → Option (CState × CState)
  | .loop h .. => DAG.loopFork g w code u h.test
  | _ => none

/-- Check the induction variable through the source trie, stability
    through the list of word reads, and the stack separately. -/
structure HeadChecks where
  induction : Bool
  stable : Bool
  stack : Bool

def Grow.headChecksIn (c : Ctx) (size : Nat) (g : Nodes) (w : Witness) (s t : CState) : Grow → HeadChecks
  | .loop h _ _ body _ =>
    let ids := h.ids ++ body.binds
    let n := (w.low.takeWhile (avoids ids)).length
    let read := c.node
    let one := ((read h.up).bind fun | .op .add [_,u] => some u | _ => none).getD 0
    ⟨decide (t.pc = s.pc ∧ h.ids.Nodup ∧ h.js.length = h.xs.length) && keeps n t.mem s.mem &&
      h.ids.all (fun j => decide (read j = some (.wvar j))) && !elem h.i body.binds &&
      decide (read h.start = some (.num 0) ∧ read one = some (.num 1) ∧
        read h.up = some (.op .add [h.i,one]) ∧ read h.test = some (.op .lt [h.i,h.count])) &&
      allBelowB h.up [h.i,one] && allBelowB h.test [h.i,h.count] && Nat.blt h.test size,
     below (fun k => !elem k ids) (h.count+1) (words g 0),
     slots g w n h.ids (h.start :: h.xs) s.tags t.tags &&
      slots g w n h.ids (h.up :: h.js) (turned w h t).tags t.tags⟩
  | _ => ⟨false,false,false⟩

def Grow.headChecks (g : Nodes) (w : Witness) (s t : CState) (p : Grow) :=
  p.headChecksIn (bare g) g.length g w s t

private theorem sourceRead (g : Nodes) : (bare g).node = Kernel.nodeAt g := by
  funext i
  have list : ∀ (xs : Nodes) (k : Nat), xs[k]? = Kernel.nodeAt xs k := by
    intro xs
    induction xs with
    | nil => intro k; cases k <;> rfl
    | cons x xs ih => intro k; cases k with
      | zero => rfl
      | succ k => exact ih k
  rw [← list]
  by_cases h : i < g.length
  · simp [Ctx.node,bare,h,index_get g i h]
  · simp [Ctx.node,bare,h]

def Grow.roundHead (g : Nodes) (w : Witness) (t j : CState) : Grow → Bool
  | .loop h _ _ body _ => headOk g w h body.binds t j
  | _ => false

theorem Grow.roundHead_ok {g w t j p}
    (all : List.all g wordy = true)
    (shape : (Grow.headChecks g w t j p).induction = true)
    (stable : (Grow.headChecks g w t j p).stable = true)
    (stack : (Grow.headChecks g w t j p).stack = true) :
    Grow.roundHead g w t j p = true := by
  cases p <;> try cases shape
  simp only [Grow.headChecks,Grow.headChecksIn,sourceRead] at shape stable stack
  rw [below_words (q := avoids _) (fun nd => by cases nd <;> rfl) _ _ 0,Nat.sub_zero] at stable
  obtain ⟨first,back⟩ := Bool.and_eq_true_iff.mp stack
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
    ⟨Bool.and_eq_true_iff.mpr ⟨shape,all⟩,stable⟩,first⟩,back⟩

private def pacedIn (c : Ctx) (g : Nodes) (h : Head) (body : List Nat) (start at_ last : Nat) : Bool :=
  (match c.node at_ with
    | some (.op .add [o,p]) => decide (p = start ∧ o < at_ ∧ p < at_) && (match c.node o with
      | some (.op .shl [f,i]) => decide (i = h.i ∧ f < o ∧ i < o) && isNum c f 5
      | _ => false)
    | _ => false) && plus c last at_ 32 && (g.take (start+1)).all (avoids (h.ids ++ body))

private def Pace.holdsIn (c : Ctx) (g : Nodes) (h : Head) (body : List Nat) (start at_ : Nat) : Pace → Bool
  | .words last => pacedIn c g h body start at_ last
  | .bytes _ => h.heeds g body start at_

private def Stop.leadsIn (start : Stop) (c : Ctx) (at_ : Stop) (g : Nodes) (h : Head) (body : List Nat) (pace : Pace) : Bool :=
  pace.holdsIn c g h body start.top at_.top && heirs (h.heeds g body) start.low at_.low

def turnedIn (ids : Trie Nat) (h : Head) (s : CState) : CState :=
  {s with tags := s.tags.map fun t => if t = .is (mw ids h.i) then .is (mw ids h.up) else t}

def Grow.roundStateIn (c : Ctx) (ids : Trie Nat) (g : Nodes) (w : Witness) (up : Stand) (j a b : CState) :
    Grow → Stage → Option ((Stage × Stage) × Stand × Turn)
  | .loop h at_ pace body rest,x =>
      let far := x.most + atMost c x.fs h.count*pace.room
      let head := fun n => ({top := at_, low := x.stop.low.map h.heir, room := .bytes n} : Stop)
      let fs := kept g h.ids x.fs
      let known := cond (few c fs h.count) (note c h.i fs) fs
      cond (Nat.ble x.most (2^241) && (pace.free || few c x.fs h.count) && (body.still || (body.deaf && rest.deaf)) && up.calm g h.ids)
        ((x.stop.room.split h.count).bind fun (each,left) =>
          cond (x.stop.leadsIn c (head left) g h body.binds pace && j.tags.all flat && decide (remember flat j.mem = j.mem))
            (some ((⟨h.test :: known,head each,far,a⟩,⟨known,head left,far+pace.room,b⟩),{up with most := far},
                ⟨(head left).after pace,far+pace.room,turnedIn ids h j,head left,b,settles w h.js body.binds b⟩)) none) none
  | _,_ => none

def Grow.roundState (g : Nodes) (w : Witness) (up : Stand) (j a b : CState) (p : Grow) (x : Stage) :=
  p.roundStateIn (bare g) (index w.ids) g w up j a b x

def Grow.roundAt (g : Nodes) (w : Witness) (up : Stand) (t j a b : CState) (p : Grow) (x : Stage) :=
  cond (p.roundHead g w t j) (p.roundState g w up j a b x) none

def Layout.headAt (l : Layout) (w : Witness) (code : List Nat) (base : Nat) (s : CState) :
    Option (CState × CState) := do
  let t ← l.below w code base hops s
  return (t,← l.join t)

/-- Where the turn and the continuation start. -/
def Grow.round (up : Stand) (p : Grow) (x : Stage) : Option ((Stage × Stage) × Stand × Turn) := do
  let (t,j) ← l.headAt w code base x.s
  let u ← l.below w code base hops j
  let (a,b) ← p.testAt g w code u
  p.roundAt g w up t j a b x

theorem Grow.roundFrom {g w l code base up t j u a b p x r}
    (entry : Layout.headAt l w code base (Stage.s x) = some (t,j))
    (step : l.below w code base hops j = some u)
    (test : Grow.testAt g w code u p = some (a,b))
    (head : Grow.roundHead g w t j p = true)
    (state : Grow.roundState g w up j a b p x = some r) :
    Grow.round g w l code base up p x = some r := by
  simpa only [Grow.round,Bind.bind,entry,step,test,Option.bind_some,Grow.roundAt,head,Bool.cond_true] using state

/-- One step, checked with what lies beside it, as in `strides`. A region on
    top and what is taken of an open one are no steps. -/
def Grow.strideWith (o : Way) (fin : List Nat → Stop → Nat → CState → Bool) (up : Stand) (turn : Option Turn) (yes : Bool) (p : Grow) (x : Stage) :
    Option Stage :=
  match p with
  | .read q j _ => cond (up.calm g [j]) (((o.go x.s).bind fun t => loadB g w x.stop code base x.fs t q j).map
      ({x with fs := readFacts g q j x.fs, s := ·})) none
  | .look q j _ => cond (up.calm g [j]) (((o.go x.s).bind fun t => lookB g w x.stop code t q j).map
      ({x with fs := kept g [j] x.fs, s := ·})) none
  | .said off j _ => cond (up.calm g [j]) (((o.go x.s).bind fun t => sayB g w x.stop code base t off j).map
      ({x with fs := kept g [j] x.fs, s := ·})) none
  | .require i data _ => ((o.go x.s).bind (DAG.fork g w code · i)).bind fun u =>
      cond (o.bad u.2 data) (some {x with fs := learnt g true i x.fs, s := u.1}) none
  | .fork .. => (p.ways g w l code base x).bind fun u =>
      cond (grows g w l code base fin up turn (p.onto (!yes)) (cond yes u.2 u.1)) (some (cond yes u.1 u.2)) none
  | .put y stop' _ => cond (Nat.ble x.most (2^241)) (((o.go x.s).bind (putWord g w code base x.stop.top stop' y x.most)).map
      ({x with stop := {x.stop with top := stop'}, most := x.most+32, s := ·})) none
  | .write temp i j _ => ((o.go x.s).bind (store g w code · temp i j)).map ({x with s := ·})
  | .peek d i n a j _ => cond (up.calm g [j] && up.cell g base x.fs x.stop d a i n)
      (((o.go x.s).bind (peekAt g w x.stop code a j)).map ({x with fs := kept g [j] x.fs, s := ·})) none
  | .poke d i n a y _ => cond (up.cell g base x.fs x.stop d a i n)
      (((o.go x.s).bind (pokeAt g w code base a y x.most)).map ({x with s := ·})) none
  | .under y stop' _ => match x.stop.low,x.stop.room with
    | some b,.bytes n => cond (Nat.ble 32 n) (((o.go x.s).bind (putUnder g w code base b stop' y)).map
        ({x with stop := {x.stop with low := some stop', room := .bytes (n-32)}, s := ·})) none
    | _,_ => none
  | .bytes off len last stop' _ => cond (Nat.ble x.most (2^241) && elem len x.fs)
      (((o.go x.s).bind (putBytes g w code base x.stop.top stop' off len last)).map
        ({x with stop := {x.stop with top := stop'}, most := x.most+(2^160+32), s := ·})) none
  | .raw off len stop' _ => cond (rawRoom x.most len x.fs)
      (((o.go x.s).bind (putRaw g w code base x.stop.top stop' off len x.most (copyBound (bare g) x.fs len))).map
        ({x with stop := {x.stop with top := stop'}, most := x.most+copyBound (bare g) x.fs len, s := ·})) none
  | .part n a b stop' _ => cond (Nat.ble x.most (2^241)) (((o.go x.s).bind (putPart g w code base x.stop.top stop' n a b x.most)).map
      ({x with stop := {x.stop with top := stop'}, most := x.most+32, s := ·})) none
  | .reply full len last stop' _ => cond (Nat.ble x.most (2^241) && elem len x.fs)
      (((o.go x.s).bind (putReply g w code base x.stop.top stop' full len last)).map
        ({x with stop := {x.stop with top := stop'}, most := x.most+(2^160+32), s := ·})) none
  | .clear stop' _ => cond (up.starts g base stop' && x.s.tags.all flat)
      (some ⟨x.fs,{x.stop with top := stop'},up.most,{x.s with mem := remember flat x.s.mem}⟩) none
  | .loop h at_ pace body _ =>
      match zeroLoop g w code base o h at_ pace body up x.fs x.stop x.most x.s with
      | some t => some ⟨filledFacts g h x.fs,{x.stop with top := at_},x.most+32*atMost (bare g) x.fs h.count,t⟩
      | none => (p.round g w l code base up x).bind fun r =>
        cond (grows g w l code base nowhere r.2.1 (some r.2.2) p.inside r.1.1) (some r.1.2) none
  | _ => none

def Grow.strides (fin : List Nat → Stop → Nat → CState → Bool) (up : Stand) (turn : Option Turn) (yes : Bool) (p : Grow) (x : Stage) :
    Option Stage :=
  p.strideWith g w l code base (l.way w code base) fin up turn yes x

def Grow.walks (fin : List Nat → Stop → Nat → CState → Bool) (up : Stand) (turn : Option Turn) : List Bool → Grow → Stage → Option Stage
  | [],_,x => some x
  | d::ds,p,x => (p.strides g w l code base fin up turn d x).bind (walks fin up turn ds (p.onto d))

variable {g w l code base} {fin : List Nat → Stop → Nat → CState → Bool} {up : Stand} {turn : Option Turn} {p : Grow} {x : Stage}

/-- A cut in a buffered span carries the unconsumed witness and restores the
    table only after checking every write against the base of the buffer. -/
def heldPortion (w : Witness) (code : List Nat) (base : Nat) (u : Cursor) : Option Cursor := do
  let (s,ids) := u
  let (t,rest) ← portionAt w.graph code strideSize ({s with mem := tableScratch s.mem},ids)
  if beneath base t.mem then some (withTable t (fixedTable s.mem),rest) else none

theorem held_step {last n u v t}
    (h : heldPortion w code base u = some v)
    (rest : heldSeries w code base last n v = some t) :
    heldSeries w code base last (n+1) u = some t := by
  obtain ⟨s,ids⟩ := u
  unfold heldPortion at h
  obtain ⟨⟨a,b⟩,step,h⟩ := Option.bind_eq_some_iff.mp h
  rw [heldSeries,step,Option.bind_some]
  by_cases ok : beneath base a.mem
  · simp [ok] at h
    subst v
    simpa only [ok,ite_true] using rest
  · simp [ok] at h

theorem held_next {s b t}
    (hb : l.spans.get (l.key s) = some b)
    (run : heldSeries w code base (b.steps % strideSize) (b.steps / strideSize) (s,b.witness) = some t)
    (stop : l.sites.get t.pc ≠ some 0) : (l.way w code base).go s = some t := by
  change l.below w code base (hops-1+1) s = some t
  rw [Layout.below,hb,Option.bind_some,heldReplay,run,Option.bind_some]
  split <;> first | rfl | contradiction

/-- A boundary between spans in an open buffer is a checked literal
    jump. The successor carries the complete stack and memory tags. -/
def heldHop (l : Layout) (w : Witness) (code : List Nat) (base : Nat) (s : CState) : Option CState :=
  ((l.spans.get (l.key s)).bind (heldReplay w code base s)).bind fun t =>
    if l.sites.get t.pc = some 0 then hop code t else none

theorem heldHop_ok {s u t n} (first : heldHop l w code base s = some u)
    (rest : l.below w code base n u = some t) : l.below w code base (n+1) s = some t := by
  obtain ⟨a,ha,step⟩ := Option.bind_eq_some_iff.mp first
  rw [Layout.below,ha,Option.bind_some]
  split at step <;> try contradiction
  rename_i site
  rw [site,step]
  exact rest

/-- Check a loop exit or back edge after a separately checked span. -/
def Grow.endsAt (g : Nodes) (w : Witness) (code : List Nat) (turn : Option Turn) (p : Grow) (x : Stage) (t : CState) : Bool :=
  match p with
  | .next js ys => turn.any fun q => Nat.ble x.most q.most && endsB g w x.stop q.last code t q.head js ys
  | .leave js ys => turn.any fun q => q.free && Nat.ble x.most q.most && endsB g w x.stop q.at_ code t q.past js ys
  | _ => false

theorem Grow.endsAt_ok {t} (step : (l.way w code base).go x.s = some t)
    (end_ : p.endsAt g w code turn x t = true) :
    grows g w l code base fin up turn p x = true := by
  cases p <;> try cases end_
  all_goals simpa only [grows,Grow.check,step,Option.any_some,Grow.endsAt] using end_

theorem Grow.ways_ok {u : Stage × Stage} (h : p.ways g w l code base x = some u)
    (yes : grows g w l code base fin up turn (p.onto true) u.1 = true)
    (no : grows g w l code base fin up turn (p.onto false) u.2 = true) : grows g w l code base fin up turn p x = true := by
  cases p <;> try cases h
  obtain ⟨t,ht,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨v,hv,rfl⟩ := Option.map_eq_some_iff.mp h
  simp only [grows,Grow.check,ht,hv,Option.any_some,Bool.and_eq_true]
  exact ⟨yes,no⟩

theorem Grow.round_ok {r} (h : p.round g w l code base up x = some r)
    (body : grows g w l code base nowhere r.2.1 (some r.2.2) p.inside r.1.1 = true)
    (rest : grows g w l code base fin up turn (p.onto true) r.1.2 = true) : grows g w l code base fin up turn p x = true := by
  unfold Grow.round Layout.headAt at h
  obtain ⟨⟨t,j⟩,start,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨t',ht,start⟩ := Option.bind_eq_some_iff.mp start
  obtain ⟨j',hj,eq⟩ := Option.bind_eq_some_iff.mp start
  cases eq
  obtain ⟨u,hu,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨a,b⟩,hv,h⟩ := Option.bind_eq_some_iff.mp h
  cases p <;> try cases hv
  simp only [Grow.testAt] at hv
  obtain ⟨checked,h⟩ := of_cond h
  simp only [Grow.roundHead] at checked
  obtain ⟨pre,h⟩ := of_cond h
  obtain ⟨⟨each,left⟩,split,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨head,h⟩ := of_cond h
  cases h
  simp only [grows,Grow.check,Layout.way,split,ht,hj,hu,hv,Option.any_some,checked,Bool.true_and]
  apply Bool.or_eq_true_iff.mpr; right
  exact Bool.and_eq_true_iff.mpr ⟨pre,Bool.and_eq_true_iff.mpr ⟨head,Bool.and_eq_true_iff.mpr ⟨body,rest⟩⟩⟩

theorem Grow.strides_ok {yes} {y : Stage} (h : p.strides g w l code base fin up turn yes x = some y)
    (next : grows g w l code base fin up turn (p.onto yes) y = true) : grows g w l code base fin up turn p x = true := by
  cases p with
  | fork i a b =>
    obtain ⟨u,hu,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨other,h⟩ := of_cond h
    cases h
    cases yes
    · exact ways_ok hu other next
    · exact ways_ok hu next other
  | loop hd at_ pace a b =>
    simp only [Grow.strides,Grow.strideWith] at h
    split at h
    · rename_i step
      cases h
      rw [grows,Grow.check,Bool.or_eq_true]
      exact .inl ((Option.any_eq_true _ _).mpr ⟨_,step,next⟩)
    obtain ⟨r,hr,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨body,h⟩ := of_cond h
    cases h
    exact round_ok hr body next
  | require i data p =>
    obtain ⟨u,hu,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨t,ht,hu⟩ := Option.bind_eq_some_iff.mp hu
    obtain ⟨bad,h⟩ := of_cond h
    cases h
    simp only [grows,Grow.check,ht,hu,Option.any_some,bad,Bool.true_and]
    exact next
  | under a stop' p =>
    obtain ⟨fs,⟨top,_ | b,n | _⟩,most,s⟩ := x <;> try cases h
    obtain ⟨le,h⟩ := of_cond h
    obtain ⟨t,ht,rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [grows,Grow.check,le,ht,Option.any_some,Bool.true_and]
    exact next
  | clear stop' p =>
    obtain ⟨pre,h⟩ := of_cond h
    cases h
    simp only [grows,Grow.check,pre,Bool.true_and]
    exact next
  | write =>
    obtain ⟨t,ht,rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [grows,Grow.check,ht,Option.any_some]
    exact next
  | read | look | said | put | peek | poke | bytes | raw | part | reply =>
    obtain ⟨pre,h⟩ := of_cond h
    obtain ⟨t,ht,rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [grows,Grow.check,pre,ht,Option.any_some,Bool.true_and]
    exact next
  | _ => cases h

/-- The address proof reads the source graph. The memory operation
    reads the lowered graph and the operand map. Check these separately
    from the instruction path on large frames. -/
def Grow.cellGuard (g : Nodes) (base : Nat) (up : Stand) (x : Stage) : Grow → Bool
  | .peek d i n a j _ => up.calm g [j] && up.cell g base x.fs x.stop d a i n
  | .poke d i n a _ _ => up.cell g base x.fs x.stop d a i n
  | _ => false

def Grow.cellStep (g : Nodes) (w : Witness) (code : List Nat) (base : Nat) (x : Stage)
    (t : CState) : Grow → Option Stage
  | .peek _ _ _ a j _ => (peekAt g w x.stop code a j t).map ({x with fs := kept g [j] x.fs, s := ·})
  | .poke _ _ _ a y _ => (pokeAt g w code base a y x.most t).map ({x with s := ·})
  | _ => none

theorem Grow.cell_ok {t y}
    (guarded : p.cellGuard g base up x = true)
    (path : l.below w code base hops x.s = some t)
    (step : p.cellStep g w code base x t = some y)
    (next : grows g w l code base fin up turn (p.onto true) y = true) :
    grows g w l code base fin up turn p x = true := by
  apply Grow.strides_ok _ next
  cases p <;> try cases guarded
  all_goals
    simp only [Grow.strides,Grow.strideWith,Layout.way,path,Option.bind_some]
    simp only [Grow.cellGuard] at guarded
    rw [guarded]
    exact step

/-- The intermediate stage of a split walk is checked on both sides. -/
theorem Grow.walks_cons {d ds y z}
    (first : p.strides g w l code base fin up turn d x = some y)
    (rest : (p.onto d).walks g w l code base fin up turn ds y = some z) :
    p.walks g w l code base fin up turn (d :: ds) x = some z := by
  rw [Grow.walks, first, Option.bind_some]
  exact rest

theorem Grow.walks_ok : ∀ {ds : List Bool} {p : Grow} {x y : Stage}, p.walks g w l code base fin up turn ds x = some y →
    grows g w l code base fin up turn (p.along ds) y = true → grows g w l code base fin up turn p x = true
  | [],_,_,_,h,rest => by cases h; exact rest
  | _::_,_,_,_,h,rest =>
    let ⟨_,hz,h⟩ := Option.bind_eq_some_iff.mp h
    strides_ok hz (walks_ok h rest)

end grows

/-! ### Buffer checks over literal tries

The kernel checks one equality per index. List scans still use the original
lists. Only lookups and the source length use the materialized graphs. -/
section
open EVM (ofStock)

theorem Graph.size_of_valid {g : Nodes} {s : Graph} (v : s.Valid g) : g.length = s.size :=
  of_decide_eq_true (Bool.and_eq_true_iff.mp v).2

theorem bare_of_index {g : Nodes} {s : Graph} (v : s.Valid g) (h : index g = s.nodes) :
    bare g = s.bare := by
  rw [bare, h, Graph.size_of_valid v]
  rfl

theorem graph_of_index {w : Witness} {l : Graph} (v : l.Valid w.low) (h : index w.low = l.nodes) :
    w.graph = l := by
  rw [Witness.graph, h, Graph.size_of_valid v]

/-- The only connection between the proposed tables and the original checks. -/
structure Indexed (g : Nodes) (w : Witness) (src low : Graph) (ids : Trie Nat) : Prop where
  source : bare g = src.bare
  size : g.length = src.size
  lower : w.graph = low
  mapping : index w.ids = ids


/-- Exact suffixes, including all later pages, so a PUSH may cross a page.
    The count is only a performance hint. Beyond it use the ordinary walk. -/
def pageTails : Nat → List Nat → List (List Nat)
  | 0,_ => []
  | n+1,code => code :: pageTails n (suffixAt code 256)

def pageAt (code : List Nat) (n : Nat) (pages : Trie (List Nat)) (pc : Nat) : List Nat :=
  if pc / 256 < n then suffixAt ((pages.get (pc/256)).getD []) (pc%256)
  else suffixAt code pc

private theorem page_get {n k : Nat} (h : k < n) (code : List Nat) :
    (pageTails n code)[k]? = some (drop (256*k) code) := by
  induction n generalizing k code with
  | zero => omega
  | succ n ih =>
    cases k with
    | zero => simp [pageTails, drop]
    | succ k =>
      rw [pageTails, List.getElem?_cons_succ, ih (by omega), suffix_eq, drop_drop]
      congr 2
      omega

theorem pageAt_eq {code n pages} (h : index (pageTails n code) = pages) :
    pageAt code n pages = suffixAt code := by
  subst pages
  funext pc
  unfold pageAt
  split
  · rename_i lt
    have len : ∀ m bs, (pageTails m bs).length = m := by
      intro m
      induction m with
      | zero => intro bs; rfl
      | succ m ih => intro bs; simp [pageTails,ih]
    rw [index_get _ _ (by rwa [len]), page_get lt]
    simp only [Option.getD_some, suffix_eq, drop_drop, Nat.div_add_mod]
  · rfl

/-- Byte access is supplied separately from the account used to
    validate a jump destination. Never decode a page in isolation. -/
abbrev Suffix := Nat → List Nat

def opcodeIn (read : Suffix) (pc : Nat) : Option (EVM.Instr × Nat) :=
  (EVM.decode (read pc)).map fun (i,len) => (i,pc+len)

def boundedPcIn (read : Suffix) (code : List Nat) (pc slot needed : Nat) : Nat :=
  match opcodeIn read pc with
  | some (.dup _,p) =>
    match opcodeIn read p with
    | some (.push bound,_) =>
      if needed ≤ bound then (PackedCall.path code pc (PackedCall.Test.ceiling.ops slot bound)).getD pc else pc
    | _ => pc
  | _ => pc

def Stand.startsIn (up : Stand) (c : Ctx) (base i : Nat) : Bool :=
  match up.over with
  | none => isNum c i base
  | some (o,n) => beyond c i o (32*n)

def Stand.cellIn (up : Stand) (c : Ctx) (base : Nat) (fs : List Nat) (stop : Stop) (depth a i n : Nat) : Bool :=
  match depth with
  | 0 => inTable c (up.startsIn c base) (up.literal base) fs stop.top a i n
  | k+1 => up.parents[k]?.any fun (last,origin) =>
    let start : Stand := {over := origin, most := 0}
    inTable c (start.startsIn c base) (start.literal base) fs last a i n

def Grow.cellGuardIn (c : Ctx) (g : Nodes) (base : Nat) (up : Stand) (x : Stage) : Grow → Bool
  | .peek d i n a j _ => up.calm g [j] && up.cellIn c base x.fs x.stop d a i n
  | .poke d i n a _ _ => up.cellIn c base x.fs x.stop d a i n
  | _ => false

def operandsIn (n : Nat) (c : Ctx) (ids : Trie Nat) (ts : List Tag) (xs : List Nat) :=
  allBelowB n xs && exactAll P c ts (xs.map (mw ids))

def peekAtIn (n : Nat) (c : Ctx) (ids : Trie Nat) (g : Nodes) (w : Witness) (stop : Stop)
    (read : Suffix) (a j : Nat) (s : CState) : Option CState :=
  let r := mw ids j
  let ts := drop 1 s.tags
  if stop.calm g [j] = true ∧ opcodeIn read s.pc = some (ofStock .mload,s.pc+1) ∧
      operandsIn n c ids s.tags [a] = true ∧ c.node r = some (.wvar j) ∧ fresh w.low j r ts = true then
    some ⟨s.pc+1,.is r :: ts,stamp (remember (live r) s.mem) (fixedTable s.mem)⟩ else none

def pokeAtIn (n : Nat) (c : Ctx) (ids : Trie Nat) (read : Suffix) (code : List Nat) (base a x cap : Nat)
    (s : CState) : Option CState :=
  let pc := boundedPcIn read code s.pc 1 cap
  let ts := drop 2 s.tags
  if opcodeIn read pc = some (ofStock .mstore,pc+1) ∧ operandsIn n c ids s.tags [a,x] = true ∧
      tidy base ts s.mem = true then
    some ⟨pc+1,ts,stamp (remember flat s.mem) (fixedTable s.mem)⟩ else none

def Grow.cellStepIn (n : Nat) (c : Ctx) (ids : Trie Nat) (g : Nodes) (w : Witness)
    (read : Suffix) (code : List Nat) (base : Nat) (x : Stage) (t : CState) : Grow → Option Stage
  | .peek _ _ _ a j _ => (peekAtIn n c ids g w x.stop read a j t).map ({x with fs := kept g [j] x.fs, s := ·})
  | .poke _ _ _ a y _ => (pokeAtIn n c ids read code base a y x.most t).map ({x with s := ·})
  | _ => none

def advanceIn (x : Graph) (read : Suffix) (s : CState) (b : Span) : Option CState :=
  let bs := read s.pc
  let len := width b.steps bs
  if piece x bs len then
    match crun P (context x bs len) b.steps {s with pc := 0} b.witness with
    | .at t => some {t with pc := s.pc + t.pc}
    | _ => none
  else none

def portionIn (x : Graph) (read : Suffix) (n : Nat) (u : Cursor) : Option Cursor :=
  let bs := read u.1.pc
  let len := width n bs
  if piece x bs len then
    (runTo (context x bs len) n ({u.1 with pc := 0},u.2)).map fun (t,ids) =>
      ({t with pc := u.1.pc+t.pc},ids)
  else none

def hopIn (read : Suffix) (code : List Nat) (s : CState) : Option CState :=
  match s.tags with
  | .lit d :: ts => cond (decide (opcodeIn read s.pc = some (ofStock .jump,s.pc+1)) && isDest code d) (some ⟨d,ts,s.mem⟩) none
  | _ => none

def holdIn (x : Graph) (read : Suffix) (base : Nat) (s : CState) (b : Span) : Option CState :=
  (advanceIn x read {s with mem := tableScratch s.mem} b).bind fun t =>
    cond (beneath base t.mem) (some (withTable t (fixedTable s.mem))) none

def heldPortionIn (x : Graph) (read : Suffix) (base : Nat) (u : Cursor) : Option Cursor := do
  let (s,ids) := u
  let (t,rest) ← portionIn x read strideSize ({s with mem := tableScratch s.mem},ids)
  if beneath base t.mem then some (withTable t (fixedTable s.mem),rest) else none

def heldSeriesIn (x : Graph) (read : Suffix) (base last : Nat) : Nat → Cursor → Option CState
  | 0,(s,ids) => holdIn x read base s ⟨last,ids⟩
  | n+1,(s,ids) => (portionIn x read strideSize ({s with mem := tableScratch s.mem},ids)).bind fun (t,rest) =>
      if beneath base t.mem then
        heldSeriesIn x read base last n (withTable t (fixedTable s.mem),rest)
      else none

def heldReplayIn (x : Graph) (read : Suffix) (base : Nat) (s : CState) (b : Span) :=
  heldSeriesIn x read base (b.steps % strideSize) (b.steps / strideSize) (s,b.witness)

def Layout.belowIn (l : Layout) (x : Graph) (read : Suffix) (code : List Nat) (base : Nat) : Nat → CState → Option CState
  | 0,_ => none
  | n+1,s => ((l.spans.get (l.key s)).bind (heldReplayIn x read base s)).bind fun t =>
    match l.sites.get t.pc with
    | some 0 => match hopIn read code t with
      | none => some t
      | some u => l.belowIn x read code base n u
    | _ => some t

def Layout.headAtIn (l : Layout) (x : Graph) (read : Suffix) (code : List Nat) (base : Nat) (s : CState) :
    Option (CState × CState) := do
  let t ← l.belowIn x read code base hops s
  return (t,← l.join t)

def heldHopIn (l : Layout) (x : Graph) (read : Suffix) (code : List Nat) (base : Nat) (s : CState) : Option CState :=
  ((l.spans.get (l.key s)).bind (heldReplayIn x read base s)).bind fun t =>
    if l.sites.get t.pc = some 0 then hopIn read code t else none

variable {g : Nodes} {w : Witness} {src low : Graph} {ids : Trie Nat} {l : Layout}
  {code : List Nat} {read : Suffix} {base last : Nat}

theorem heldSeriesIn_graph (n : Nat) (u : Cursor) :
    heldSeriesIn w.graph (suffixAt code) base last n u = heldSeries w code base last n u := by
  induction n generalizing u with
  | zero => cases u; rfl
  | succ n ih =>
    cases u
    simp only [heldSeriesIn, heldSeries, ih]
    rfl

theorem heldReplayIn_graph (s : CState) :
    heldReplayIn w.graph (suffixAt code) base s = heldReplay w code base s := by
  funext b
  exact heldSeriesIn_graph _ _

theorem Layout.belowIn_graph (n : Nat) (s : CState) :
    l.belowIn w.graph (suffixAt code) code base n s = l.below w code base n s := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    simp only [Layout.belowIn, Layout.below, heldReplayIn_graph, ih]
    rfl

-- Return the original equations, so the existing consuming lemmas and
-- the public Part declarations keep their types.
theorem Indexed.guard {up x p} (v : Indexed g w src low ids)
    (h : Grow.cellGuardIn src.bare g base up x p = true) : Grow.cellGuard g base up x p = true := by
  rw [← v.source] at h
  cases p <;> exact h

theorem Indexed.step {x t p y} (v : Indexed g w src low ids) (bytes : read = suffixAt code)
    (h : Grow.cellStepIn src.size low.bare ids g w read code base x t p = some y) :
    Grow.cellStep g w code base x t p = some y := by
  rw [bytes, ← v.size, ← v.lower, ← v.mapping] at h
  cases p <;> exact h

theorem Indexed.below {n s t} (v : Indexed g w src low ids) (bytes : read = suffixAt code)
    (h : l.belowIn low read code base n s = some t) : l.below w code base n s = some t := by
  rwa [bytes, ← v.lower, Layout.belowIn_graph] at h

theorem Indexed.headAt {s t} (v : Indexed g w src low ids) (bytes : read = suffixAt code)
    (h : l.headAtIn low read code base s = some t) : l.headAt w code base s = some t := by
  rwa [bytes, ← v.lower, Layout.headAtIn, Layout.belowIn_graph] at h

theorem Indexed.hop {s t} (v : Indexed g w src low ids) (bytes : read = suffixAt code)
    (h : heldHopIn l low read code base s = some t) : heldHop l w code base s = some t := by
  rwa [bytes, ← v.lower, heldHopIn, heldReplayIn_graph] at h

theorem Indexed.portion {u t} (v : Indexed g w src low ids) (bytes : read = suffixAt code)
    (h : heldPortionIn low read base u = some t) : heldPortion w code base u = some t := by
  rw [bytes, ← v.lower] at h
  exact h

theorem Indexed.series {u t n} (v : Indexed g w src low ids) (bytes : read = suffixAt code)
    (h : heldSeriesIn low read base last n u = some t) : heldSeries w code base last n u = some t := by
  rwa [bytes, ← v.lower, heldSeriesIn_graph] at h

end

section
variable (g : Nodes) (w : Witness) (l : Layout) (code : List Nat) (base : Nat)

/-- A fixed child region gets its own byte budget and stack frame. -/
def Grow.enterIn (c : Ctx) (up : Stand) (x : Stage) : Grow → Option (Stage × Stand)
  | .built start n none b f out p =>
    let ids := b.binds ++ out.binds
    let far := x.most + 32*n
    cond (!f.across && Nat.ble x.most (2^241) && Nat.ble n (2^32) &&
        (b.still || !out.still || p.deaf) && up.calm g ids && x.stop.calm g ids &&
        beyond c start x.stop.top (32*n) && x.s.tags.all flat)
      (some (⟨x.fs,start,far,{x.s with mem := remember flat x.s.mem}⟩,up.above x.stop.top n far)) none
  | _ => none

def Grow.enter (up : Stand) (x : Stage) (p : Grow) := p.enterIn g (bare g) up x

def Grow.child : Grow → Grow
  | .built _ _ _ b _ _ _ => b
  | p => p

def Grow.afterChild : Grow → Grow
  | .built _ _ _ _ _ _ p => p
  | p => p

/-- Hand the child back only at the exact stage used by the continuation. -/
def Grow.resumeAt (x z : Stage) : Grow → List Nat → Stop → Nat → CState → Bool
  | .built _ n none _ f out _ => fun fs stop size t =>
    f.hand g w code base (l.way w code base).go (some (x.stop.top,n)) (x.most+32*n) stop.top size (elem · fs) out
      (fun r => decide ((⟨kept g out.binds fs,x.stop,x.most,r⟩ : Stage) = z)) t
  | _ => nowhere

variable {g w l code base} {fin : List Nat → Stop → Nat → CState → Bool} {up : Stand} {turn : Option Turn}
  {p : Grow} {x y z : Stage} {inner : Stand}

theorem Grow.enter_ok (h : p.enter g up x = some (y,inner))
    (body : grows g w l code base (p.resumeAt g w l code base x z) inner none p.child y = true)
    (rest : grows g w l code base fin up turn p.afterChild z = true) :
    grows g w l code base fin up turn p x = true := by
  cases p <;> try cases h
  case built start n wide b f out p =>
    cases wide <;> try cases h
    simp only [Grow.enter,Grow.enterIn] at h
    obtain ⟨pre,h⟩ := of_cond h
    cases h
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at pre
    obtain ⟨⟨⟨⟨⟨⟨⟨across,small⟩,room⟩,still⟩,calm⟩,below⟩,startOk⟩,tags⟩ := pre
    rw [grows,Grow.check,ite_eq_right (by simp [across])]
    refine Bool.and_eq_true_iff.mpr ⟨by simp only [small,room,still,calm,below,startOk,tags,Bool.and_self],?_⟩
    refine b.check_mono (fin := Grow.resumeAt g w l code base x z (.built start n none b f out p))
      ?_ _ _ _ _ _ _ body
    intro fs stop size t ok
    rw [Grow.resumeAt] at ok
    refine Front.hand_mono (fun r eq => ?_) ok
    cases of_decide_eq_true eq
    exact rest
end

/-- Of a flow that opens a region: where that lies, the steps that fill it and,
    where the check goes on from `x`, that the bytes are taken and lead there.
    An end leads nowhere. -/
def Flow.base : Flow → Nat
  | .built base _ _ _ _ _ => base
  | _ => 0

def Flow.fills : Flow → Grow
  | .built _ _ b _ _ _ => b
  | _ => .done 0

def Flow.closing (g : Nodes) (w : Witness) (code : List Nat) (p : Flow) (x : Option Spot) : List Nat → Stop → Nat → CState → Bool :=
  match p with
  | .built base _ _ xs o _ => fun fs stop size t => o.check g w code (atLit (xs.lies g w base stop size t)) (elem · fs) t fun r =>
      (shut r).any fun r => decide (some (kept g o.binds fs,r) = x)
  | _ => nowhere

/-- The region is open at `y`. -/
def opens (g : Nodes) (w : Witness) (p : Flow) (fs : List Nat) (s : CState) (y : Stage) : Bool :=
  match p with
  | .built base start b _ o p => (b.still || !o.still || p.deaf) && g.all wordy && w.low.all wordy &&
      decide ((begin g base start s).map (⟨fs,start,base+1,·⟩) = some y)
  | _ => false

private theorem opens_with {arms g w l code goal past} {p : Flow} {fs s} {x : Option Spot} {y : Stage} (h : opens g w p fs s y = true)
    (steps : grows g w l code p.base (p.closing g w code x) ⟨none,p.base+1,[]⟩ none p.fills y = true)
    (rest : ∀ z, x = some z → checkIn arms g w l code (p.onto true) z.1 z.2 goal past = true) : checkIn arms g w l code p fs s goal past = true := by
  cases p <;> try cases h
  simp only [opens,Bool.and_eq_true] at h
  obtain ⟨⟨⟨still,gw⟩,lw⟩,h⟩ := h
  obtain ⟨t,ht,rfl⟩ := Option.map_eq_some_iff.mp (of_decide_eq_true h)
  rw [checkIn,Bool.and_eq_true]
  refine ⟨still,builtOk_mono (go := fun fs r => decide (some (fs,r) = x)) (fun fs r eq => rest _ (of_decide_eq_true eq).symm) ?_⟩
  simp only [builtOk,ht,gw,lw,Option.any_some,Bool.true_and]
  exact steps

theorem opens_ok {arms g w l code goal past} {p : Flow} {fs s} {x : Spot} {y : Stage} (h : opens g w p fs s y = true)
    (steps : grows g w l code p.base (p.closing g w code (some x)) ⟨none,p.base+1,[]⟩ none p.fills y = true)
    (rest : checkIn arms g w l code (p.onto true) x.1 x.2 goal past = true) : checkIn arms g w l code p fs s goal past = true :=
  opens_with h steps fun _ eq => by cases eq; exact rest

theorem opens_last {arms g w l code goal past} {p : Flow} {fs s} {y : Stage} (h : opens g w p fs s y = true)
    (steps : grows g w l code p.base (p.closing g w code none) ⟨none,p.base+1,[]⟩ none p.fills y = true) :
    checkIn arms g w l code p fs s goal past = true := opens_with h steps fun _ eq => by cases eq

/-! ### Where to cut

Nothing here is proved: a wrong part is refused. What the kernel builds for a
declaration goes with how many instructions it runs. -/

/-- How many instructions one declaration of a large entry runs, unless a
    single step has more. -/
def most := Obligation.instructions

/-- The parts of a check of the steps that fill a region. -/
inductive Fill where
  | whole
  | cell (t : CState) (y : Stage) (rest : Fill)
  | via (path : List CState) (t : CState)
  | ending (b : Span) (cuts : List Cursor) (t : CState)
  | walk (ds : List Bool) (first x : Stage) (rest : Fill)
  | fork (x y : Stage) (yes no : Fill)
  | nest (x y : Stage) (up : Stand) (body rest : Fill)
  | turn (t j u : CState) (x y : Stage) (up : Stand) (back : Turn) (turn rest : Fill)

/-- The check of a flow from a place: whole, along a way up to `x` and from
    there on, or each way of a `choose`, or the arms of a `branch` and what
    follows them, or a turn of a loop and what follows the loop, or the steps
    of an open region and what follows them, which an end does not have. -/
inductive Part where
  | whole
  | walk (ds : List Bool) (x : Spot) (rest : Part)
  | long (d : Bool) (b : Span) (cuts : List Cursor) (t : CState) (x : Spot) (rest : Part)
  | fork (x y : Spot) (yes no : Part)
  | meet (x y z : Spot) (yes no rest : Part)
  | turn (x y : Spot) (back : CState) (turn rest : Part)
  | opens (y : Stage) (steps : Fill) (rest : Option (Spot × Part))

/-- The parts of a check, what the first of them costs and what all do. -/
structure Found (α : Type := Part) where
  cost : Nat
  total : Nat
  parts : α

namespace Found

/-- What a check costs beside others in one declaration. One in parts
    stays alone. -/
def alone (a : Found) (most := most) : Nat := match a.parts with
  | .whole => a.cost
  | _ => most+1

/-- One step before, of cost `n`, that leads to `x`. -/
def before (a : Found) (yes : Bool) (n : Nat) (x : Spot) (most := most) : Found :=
  let far : Found := ⟨n,a.total+n,.walk [yes] x a.parts⟩
  if a.cost + n > most then far else match a.parts with
  | .whole => ⟨a.cost+n,a.total+n,.whole⟩
  | .walk ds y rest => ⟨a.cost+n,a.total+n,.walk (yes::ds) y rest⟩
  | _ => far

/-- The same in an open region. -/
def under (a : Found Fill) (yes : Bool) (n : Nat) (x : Stage) (most : Nat) : Found Fill :=
  let far : Found Fill := ⟨n,a.total+n,.walk [yes] x x a.parts⟩
  if a.cost + n > most then far else match a.parts with
  | .whole => ⟨a.cost+n,a.total+n,.whole⟩
  | .walk ds _ y rest => ⟨a.cost+n,a.total+n,.walk (yes::ds) x y rest⟩
  | _ => far

end Found

/-- How many steps a flow has. -/
def Flow.steps : Flow → Nat
  | .method p => p.steps
  | .choose _ a b | .loop _ a b => a.steps + b.steps + 1
  | .branch _ a b p => a.steps + b.steps + p.steps + 1
  | .require _ _ p | .read _ _ p | .write _ _ _ p | .log _ _ p | .arg _ _ p | .closed _ _ _ p | .ask _ _ _ p | .look _ _ p
  | .create _ _ _ _ p | .code _ _ _ p | .reply _ _ p | .alias _ _ p | .built _ _ _ _ _ p => p.steps + 1
  | _ => 1

/-- How many instructions `Layout.along` runs. -/
def Layout.length (l : Layout) (w : Witness) (code : List Nat) : Nat → CState → Nat
  | 0,_ => 0
  | n+1,s => match l.spans.get (l.key s) with
    | none => 0
    | some b => b.steps + ((advance w.graph code s b).bind fun t =>
        if l.sites.get t.pc == some 0 then (hop code t).map (l.length w code n) else none).getD 0

/-- Record intermediate states only for large spans without a shared-code jump.
    Each state will be checked against its predecessor in a separate declaration. -/
private def directCuts (l : Layout) (w : Witness) (code : List Nat) (s : CState) (held : Option Nat := none) :
    Option (Span × List Cursor × CState) := do
  let b ← l.spans.get (l.key s)
  _root_.guard (b.steps ≥ 2 * strideSize)
  let mut u := (s,b.witness)
  let mut cuts := []
  for _ in [:b.steps / strideSize] do
    u ← match held with
      | some base => heldPortion w code base u
      | none => portionAt w.graph code strideSize u
    cuts := u :: cuts
  let t ← match held with
    | some base => heldSeries w code base (b.steps % strideSize) 0 u
    | none => series w.graph code (b.steps % strideSize) 0 u
  _root_.guard (l.sites.get t.pc != some 0)
  return (b,cuts.reverse,t)

/-- `Found.of` for the steps that fill a region. One that `Grow.strides` does
    not take is in one part with all that follow it. -/
partial def Found.fill (most : Nat) (g : Nodes) (w : Witness) (l : Layout) (code : List Nat) (base : Nat)
    (fin : List Nat → Stop → Nat → CState → Bool) (up : Stand) (turn : Option Turn) (p : Grow) (x : Stage) : Option (Found Fill) := do
  let wide := g.length > Obligation.wideBuffer
  let span := l.length w code hops
  let own := 2 + span x.s
  let on (beside : Nat) := (p.strides g w l code base fin up turn true x).bind fun y =>
    (Found.fill most g w l code base fin up turn (p.onto true) y).map (·.under true (own+beside) y most)
  match p with
  | .next .. | .leave .. =>
    if wide || own > most then
      let mut path := []
      let mut cur := x.s
      for _ in [:hops-1] do
        let some next := heldHop l w code base cur | break
        path := next :: path
        cur := next
      if !path.isEmpty || (wide && own < 2 * strideSize) then
        let t ← l.below w code base (hops-path.length) cur
        _root_.guard (p.endsAt g w code turn x t)
        return ⟨own,if wide then most+1 else own,.via path.reverse t⟩
    if let some (b,cuts,t) := directCuts l w code x.s (some base) then
      if p.endsAt g w code turn x t then return ⟨own,own,.ending b cuts t⟩
    _root_.guard (grows g w l code base fin up turn p x)
    return ⟨own,own,.whole⟩
  | .fork _ a b =>
    let (x,y) ← p.ways g w l code base x
    let c ← Found.fill most g w l code base fin up turn a x
    let d ← Found.fill most g w l code base fin up turn b y
    let beside (c : Found Fill) := match c.parts with
      | .whole => own + c.cost ≤ most
      | _ => false
    if beside d && (c.cost ≥ d.cost || !beside c) then return c.under true (own+d.cost) x most
    if beside c then return d.under false (own+c.cost) y most
    return ⟨own,own+c.total+d.total,.fork x y c.parts d.parts⟩
  | .loop _ _ _ body rest =>
    -- A bulk copy has no back edge. Count its seven instructions as one
    -- stride, including the two already charged in `own`.
    let some (t,j) := l.headAt w code base x.s | on 5
    let some u := l.below w code base hops j | on 5
    let some (a,b) := p.testAt g w code u | on 5
    let some ((x,y),up',back) := p.roundAt g w up t j a b x | on 5
    let own := own + span back.head
    let c ← Found.fill most g w l code base nowhere up' (some back) body x
    if !wide && own + c.total ≤ most then return ← on (span back.head + c.total)
    let e ← Found.fill most g w l code base fin up turn rest y
    return ⟨own,own+c.total+e.total,.turn t j u x y up' back c.parts e.parts⟩
  | .peek .. | .poke .. =>
    unless wide do return ← on 0
    let t ← l.below w code base hops x.s
    let y ← p.cellStep g w code base x t
    let rest ← Found.fill most g w l code base fin up turn (p.onto true) y
    return ⟨own,own+rest.total,.cell t y rest.parts⟩
  | .write .. | .read .. | .look .. | .said .. | .require .. | .put .. | .under .. | .bytes .. | .raw .. | .part .. | .reply .. | .clear .. => on 0
  | .built _ _ none b f out rest =>
    -- A terminal child has no continuation to recover with leads.
    -- Check this arm in place so its siblings still admit cuts.
    if out.ends then
      _root_.guard (grows g w l code base fin up turn p x)
      return ⟨own,own,.whole⟩
    let some (y,inner) := p.enter g up x
      | if grows g w l code base fin up turn p x then some ⟨own,own,.whole⟩ else none
    let o := l.way w code base
    let (fs,s) ← b.leads g w code base o (out == .close) (fun fs stop size r =>
      (f.leads g w code base o.go inner.over stop.top size (elem · fs) out r).map fun t =>
        (kept g out.binds fs,t)) inner y.fs y.stop y.s
    let z : Stage := {x with fs,s}
    let c ← Found.fill most g w l code base (p.resumeAt g w l code base x z) inner none b y
    let e ← Found.fill most g w l code base fin up turn rest z
    return ⟨own,own+c.total+e.total,.nest y z inner c.parts e.parts⟩
  | _ => if grows g w l code base fin up turn p x then some ⟨own,own,.whole⟩ else none

/-- Find the parts of a check that holds, each of `most` instructions. `past`
    is as in `checkIn`. -/
partial def Found.of (most : Nat) (arms : List Arm) (g : Nodes) (w : Witness) (l : Layout) (code : List Nat) (goal : Option CState)
    (p : Flow) (fs : List Nat) (s : CState) (past : Option (Nat × CState) := none) : Option Found := do
  let span := l.length w code hops
  let own := 2 + span s
  let before (a : Found) (d : Bool) (n : Nat) (x : Spot) : Found :=
    match directCuts l w code s with
    | some (b,cuts,t) => ⟨n,a.total+n,.long d b cuts t x a.parts⟩
    | none => a.before d n x most
  let on (beside : Nat) := (strides arms g w l code goal past true p fs s).firstM fun x =>
    (Found.of most arms g w l code goal (p.walkNext true) x.1 x.2 past).map (before · true (own+beside) x)
  match p with
  | .choose i a b =>
    let (u,v) ← (l.next w code s).bind (DAG.fork g w code · i)
    let (x,y) := ((learn (bare g) 16 true i fs,u),(learn (bare g) 16 false i fs,v))
    let c ← Found.of most arms g w l code goal a x.1 x.2 past
    let d ← Found.of most arms g w l code goal b y.1 y.2 past
    let beside (c : Found) := match c.parts with
      | .whole => own + c.cost ≤ most
      | _ => false
    if beside d && (c.cost ≥ d.cost || !beside c) then return before c true (own+d.cost) x
    if beside c then return before d false (own+c.cost) y
    return ⟨own,own+c.total+d.total,.fork x y c.parts d.parts⟩
  | .branch i a b _ =>
    let t ← l.next w code s
    let (u,v) ← DAG.fork g w code t i
    let j ← l.join t
    let c ← Found.of most arms g w l code (some j) a (learn (bare g) 16 true i fs) u
    let d ← Found.of most arms g w l code (some j) b (learn (bare g) 16 false i fs) v
    if own + c.total + d.total ≤ most then return ← on (c.total+d.total)
    let rest := (kept g (a.binds ++ b.binds) fs,j)
    let e ← Found.of most arms g w l code goal (p.onto true) rest.1 j past
    return ⟨own,own+c.total+d.total+e.total,.meet (learn (bare g) 16 true i fs,u) (learn (bare g) 16 false i fs,v) rest
      c.parts d.parts e.parts⟩
  | .loop h body rest =>
    let t ← l.next w code s
    if (residentCopy code t).isSome then
      if checkIn arms g w l code p fs s goal past then return ⟨own,own,.whole⟩ else failure
    let j ← l.join t
    let u ← l.next w code j
    let (a,b) ← DAG.loopFork g w code u h.test
    let (fs,back) := (kept g h.ids fs,turned w h j)
    let c ← Found.of most arms g w l code (some back) body fs a (p.leaves b)
    if own + span j + c.total ≤ most then return ← on (span j + c.total)
    let e ← Found.of most arms g w l code goal rest fs b past
    return ⟨own+span j,own+span j+c.total+e.total,.turn (fs,a) (fs,b) back c.parts e.parts⟩
  | .require .. | .read .. | .write .. | .log .. | .arg .. | .closed .. | .ask .. | .look .. | .create .. | .code ..
  | .reply .. | .alias .. => on 0
  | .built base start b xs o q =>
    let y : Stage := ⟨fs,start,base+1,← begin g base start s⟩
    let last := match o with | .ret | .revert => true | _ => false
    -- Only propose the exit here. The kernel checks each piece of the
    -- buffer below, so checking the whole region in strides repeats it.
    let x := if last then none else b.leads g w code base (l.way w code base) (o == .close) (fun fs stop size t =>
      ((o.leads g w code (atLit (xs.lies g w base stop size t)) (elem · fs) t).bind shut).map fun r =>
        (kept g o.binds fs,r)) {most := 0} fs start y.s
    _root_.guard (last || x.isSome)
    let c ← Found.fill most g w l code base (p.closing g w code x) ⟨none,base+1,[]⟩ none b y
    if own + c.total ≤ most then
      return ← if last then some ⟨own+c.total,own+c.total,.whole⟩ else on c.total
    let some x := x | return ⟨own,own+c.total,.opens y c.parts none⟩
    let e ← Found.of most arms g w l code goal q x.1 x.2 past
    return ⟨own,own+c.total+e.total,.opens y c.parts (some (x,e.parts))⟩
  | .method q => if checkIn arms g w l code p fs s goal past then some ⟨4+q.steps/4,4+q.steps/4,.whole⟩ else none
  | _ => if checkIn arms g w l code p fs s goal past then some ⟨own,own,.whole⟩ else none

/-! ### Where to cut `follow`

As above, nothing here is proved. A cut is taken only where `Match.cuts` holds,
so an entry that `follow` accepts as a whole is accepted in parts too. -/

/-- The parts of `follow`: whole, up to a cut and from there on, or the ways
    and the rest of a `choose`, a `branch` or a loop. -/
inductive Split where
  | whole
  | buffer (a b : Flow) (plan : Plan) (st : Seen)
  | cut (n : Nat × Nat) (on : Seen) (rest : Split)
  | fork (yes no : Split)
  | meet (yes no rest : Split)
  | turns (t : Seen) (turn rest : Split)
  deriving Inhabited

namespace Match
variable (m : Match)

/-- What is known in a loop before its test. -/
def round (pl : Plan) (st : Seen) : Flow → Option Seen
  | .loop h _ _ =>
    let st := m.visits pl.size pl.lo st
    ((m.both st (ones (m.reach st h.count)) h.i).bind (m.boths h.js)).map (m.visits (h.test+1-h.i) h.i)
  | _ => none

/-- The bits from `lo` on that `new` finds in a stretch of `n`. It tells whether
    a mask of nodes has some, so a stretch without any is asked for once. -/
partial def found (new : Nat → Nat → Bool) (lo n s : Nat) : Nat :=
  if n == 0 || !new lo n then s else if n == 1 then mark s lo else
    found new (lo+n/2) (n-n/2) (found new lo (n/2) s)

/-- The least number from `lo` on, below `hi`, for which `holds`. -/
partial def lowest (holds : Nat → Bool) (lo hi : Nat) : Nat :=
  if hi ≤ lo then lo else let mid := (lo+hi)/2
    if holds mid then lowest holds lo mid else lowest holds (mid+1) hi

/-- What is known after a buffer. `copies` says only whether something holds
    wherever it ends, so this asks for the nodes that it learns. -/
def after (pl : Plan) (st : Seen) : Flow → Flow → Option Seen
  | .built _ _ s l o _,.built _ _ s' l' o' _ =>
    let holds (f : Seen → Bool) := m.pairing.built (fun st => f (m.visits pl.other.size pl.other.lo st)) s s' l l' o o' st
    let more (f : Seen → Nat) :=
      let known := f st
      let new (lo n : Nat) := cond (Nat.beq n 1) (!bit known lo && holds fun st => bit (f st) lo)
        (!holds fun st => Nat.beq (Nat.land (Nat.shiftRight (f st) lo) (2^n-1)) (Nat.land (Nat.shiftRight known lo) (2^n-1)))
      found new 0 m.a.nodes known
    cond (holds fun _ => true) (some {st with
      seen := more (·.seen), done := more (·.done)
      top := lowest (fun x => holds fun st => Nat.ble st.top x) st.top m.a.nodes
      tip := lowest (fun x => holds fun st => Nat.ble st.tip x) st.tip m.b.nodes}) none
  | _,_ => none

/-- What is known after the first step, as `follow` has it. -/
def past (pl : Plan) (st : Seen) (p q : Flow) : Option Seen :=
  let was := st
  let st := m.visits pl.size pl.lo st
  let bound (v j : Nat) := cond pl.skip (m.one st v j) (m.both st v j)
  match p with
  | .read r j _ => bound r.width j
  | .write .. | .log .. => some st
  | .method _ => some was
  | .require i _ _ | .choose i _ (.revert _) => some (cond pl.skip st (m.know 16 true i st))
  | .arg _ j _ | .closed _ _ j _ | .look _ j _ | .reply _ j _ => m.both st (W-1) j
  | .ask _ _ j _ => m.both st 1 j
  | .create _ _ _ j _ => m.both st (2^160-1) j
  | .code _ _ js _ => m.boths js st
  | .alias y j _ => (bound (m.reach st y) j).map fun s =>
    let s := {s with same := (j,y)::s.same}
    cond (pl.skip && bit s.done y && Nat.beq (m.at_ j) (m.at_ y)) {s with done := mark s.done j} s
  | .branch .. => some (m.met pl was)
  | .loop .. => (m.round pl was p).map fun t => m.within false t p
  | .built .. => m.after pl st p q
  | _ => none

/-- Where `follow` can stop, the steps of the first flow before each, and what
    it knows there. -/
structure Stop where
  steps : Nat
  n : Nat × Nat
  on : Seen

/-- The stops within `limit` steps, or the first one after them. A step of more
    than `limit` ends the way, and so does one with two ways on. -/
partial def stops (limit : Nat) (p : Flow) (pl : Plan) (st : Seen) (q : Flow) : List Stop :=
  let good (x : Stop) := m.cuts x.n p pl st q x.on
  let rec go (at_ : Stop) (p' : Flow) (pl' : Plan) (q' : Flow) (found : List Stop) : List Stop :=
    let next := p'.drop 1
    let own := p'.steps - next.steps
    -- Leave a large buffer for its own check, including one inside a turn.
    let separate := Obligation.visited < m.a.nodes && p'.buffered && (own > 1 || p' matches .built ..)
    if separate || limit < own || (limit < at_.steps + own && !found.isEmpty) then found else match p' with
    | .built _ _ _ _ _ (.finish _) | .built _ _ _ _ _ (.buffer ..) => found
    | _ => match m.past pl' at_.on p' q' with
      | none => found
      | some on =>
        let x : Stop := ⟨at_.steps+own,(at_.n.1+1,cond pl'.skip at_.n.2 (at_.n.2+1)),on⟩
        let found := if good x then x::found else found
        go x next (Plan.drop p' 1 pl') (cond pl'.skip q' (q'.drop 1)) found
  go ⟨0,(0,0),st⟩ p pl q []

/-- The parts of a check that holds, each of about `limit` steps. -/
partial def split (limit : Nat) (p : Flow) (pl : Plan) (st : Seen) (q : Flow) : Split :=
  if pl.other.size > Obligation.stretch && (match p,q with
      | .built _ _ _ ⟨none,[]⟩ .close _,.built _ _ _ ⟨none,[]⟩ .close _ => true
      | _,_ => false) then .buffer p q pl st
  else if p.steps ≤ limit && !(Obligation.visited < m.a.nodes && p.buffered) then .whole else match p,q with
  | .built ..,.built .. => .buffer p q pl st
  | .choose _ x y,.choose _ x' y' =>
    .fork (split limit x (pl.side true) (m.side true p pl st) x') (split limit y (pl.side false) (m.side false p pl st) y')
  | _,_ => match m.stops limit p pl st q with
    | x::_ => .cut x.n x.on (split limit (p.drop x.n.1) (Plan.drop p x.n.1 pl) x.on (q.drop x.n.2))
    | [] => match p,q with
      | .branch _ x y r,.branch _ x' y' r' =>
        .meet (split limit x pl.next (m.side true p pl st) x') (split limit y pl.other.next (m.side false p pl st) y')
          (split limit r pl.other.other (m.met pl st) r')
      | .loop _ x r,.loop _ x' r' => match m.round pl st p with
        | some t => .turns t (split limit x pl.next (m.within true t p) x') (split limit r pl.other (m.within false t p) r')
        | none => .whole
      | _,_ => .whole

end Match

/-- A claim of a code is one of the same bytes written another way. -/
theorem at_code {b c : List Nat} (h : b = c) {P : List Nat → Prop} (claim : P b) : P c := h ▸ claim

/-- info: 'Tarn.Tx.DAG.same_follow' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms same_follow

/-- info: 'Tarn.Tx.DAG.walked_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms walked_ok

/-- info: 'Tarn.Tx.DAG.meets_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms meets_ok

/-- info: 'Tarn.Tx.DAG.forked_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms forked_ok

/-- info: 'Tarn.Tx.DAG.turns_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms turns_ok

/-- info: 'Tarn.Tx.DAG.opens_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms opens_ok

/-- info: 'Tarn.Tx.DAG.Grow.walks_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Grow.walks_ok

end Tarn.Tx.DAG

namespace Tarn.Tx.DAG
open Kernel

/-- Expose the same head, fork and back edge as round_ok, without
    requiring the turn itself to be one uninterrupted symbolic run. -/
theorem Grow.fixedRound {g w l code base h top body rest bound fs s r}
    (step : Grow.round g w l code base ⟨none,bound,[]⟩
      (.loop h top (.bytes 0) body rest) ⟨fs,top,bound,s⟩ = some r) :
    ∃ t j u, l.below w code base hops s = some t ∧
      headOk g w h body.binds t j = true ∧
      Stop.leads (top : Stop) top g h body.binds (.bytes 0) = true ∧
      j.tags.all flat = true ∧ remember flat j.mem = j.mem ∧
      l.below w code base hops j = some u ∧
      loopFork g w code u h.test = some (r.1.1.s,r.1.2.s) ∧
      r.2.2.head = turned w h j := by
  unfold Grow.round Layout.headAt at step
  obtain ⟨⟨t,j⟩,start,step⟩ := Option.bind_eq_some_iff.mp step
  obtain ⟨t',ht,start⟩ := Option.bind_eq_some_iff.mp start
  obtain ⟨j',_,eq⟩ := Option.bind_eq_some_iff.mp start
  cases eq
  obtain ⟨u,hu,step⟩ := Option.bind_eq_some_iff.mp step
  obtain ⟨⟨a,b⟩,hv,step⟩ := Option.bind_eq_some_iff.mp step
  obtain ⟨ok,step⟩ := of_cond step
  obtain ⟨_,step⟩ := of_cond step
  obtain ⟨⟨each,left⟩,split,step⟩ := Option.bind_eq_some_iff.mp step
  cases split
  obtain ⟨head,step⟩ := of_cond step
  cases step
  obtain ⟨test,mem⟩ := Bool.and_eq_true_iff.mp head
  obtain ⟨pace,flat_⟩ := Bool.and_eq_true_iff.mp test
  exact ⟨_,_,_,ht,ok,pace,flat_,of_decide_eq_true mem,hu,hv,rfl⟩

theorem Grow.testBound {g w h ids s t cd e} (ok : headOk g w h ids s t = true) :
    value g cd e h.test ≤ 1 := by
  simp only [headOk,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_,_,_⟩,_⟩,_⟩,_⟩,_,_,_,ntest⟩,_⟩,btest⟩,_⟩,_⟩,_⟩,_⟩,_⟩ := ok
  rw [show value g cd e h.test = _ from Kernel.den_op _ _ _ _ _ ntest (allBelowB_sound _ btest)]
  show (if _ < _ then 1 else 0) ≤ 1
  split <;> decide

end Tarn.Tx.DAG
