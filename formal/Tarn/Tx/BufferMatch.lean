import Tarn.Tx.Parts

namespace Tarn.Tx.DAG
/-- A buffer already follows the nodes used by its contents. Try leaving
    out the second pass over those nodes at exit. Keep the original plan
    when later steps need facts that only the second pass establishes. -/
def Plan.singlePass : Flow → Plan → Plan
  | .built _ _ _ _ _ p, .step a b s n _ => .step a b s (singlePass p n) .done
  | .choose _ p q, .step a b s n o | .loop _ p q, .step a b s n o =>
      .step a b s (singlePass p n) (singlePass q o)
  | .branch _ p q r, .step a b s n (.step c d u o t) =>
      .step a b s (singlePass p n) (.step c d u (singlePass q o) (singlePass r t))
  | .read _ _ p, .step a b s n o | .write _ _ _ p, .step a b s n o
  | .log _ _ p, .step a b s n o | .require _ _ p, .step a b s n o
  | .method p, .step a b s n o | .arg _ _ p, .step a b s n o
  | .closed _ _ _ p, .step a b s n o | .ask _ _ _ p, .step a b s n o
  | .look _ _ p, .step a b s n o | .code _ _ _ p, .step a b s n o
  | .create _ _ _ _ p, .step a b s n o | .reply _ _ p, .step a b s n o
  | .alias _ _ p, .step a b s n o => .step a b s (singlePass p n) o
  | _, pl => pl

namespace BufferMatch

/-- Check a slice of a graph without reducing any preceding lookups. -/
def wordRange (c : Kernel.Ctx) (lo : Nat) : Nat → Bool
  | 0 => true
  | n+1 => (match c.node (lo+n) with | some x => wordy x | none => false) && wordRange c lo n

theorem words_next {c : Kernel.Ctx} {lo n : Nat} (part : wordRange c lo n = true)
    (prev : allWords c lo = true) : allWords c (lo+n) = true := by
  induction n with
  | zero => exact prev
  | succ n ih =>
    rw [wordRange, Bool.and_eq_true] at part
    rw [Nat.add_succ, allWords, Bool.and_eq_true]
    exact ⟨part.1, ih part.2⟩

theorem worded_of {m : Match} {a : Flow} (x : allWords m.a m.a.nodes = true)
    (y : allWords m.b m.b.nodes = true) : m.worded a = true := by
  simp [Match.worded, x, y]

abbrev Carried := Option (Nat × List Nat × List Nat)

/-- Unprocessed tails of a stack of fixed buffers. Each close returns to
    the two continuations of its parent, with the same checked node map. -/
inductive Pending where
  | handoff (js : Goal) (pl : Plan) (p q : Flow)
  | more (p q : Grow) (t : Carried) (parent : Pending)

def Pending.resume (m : Match) : Pending → Seen → Bool
  | .handoff js pl (.built _ _ _ l o p) (.built _ _ _ r v q),st =>
    m.pairing.hands (fun s => follow m js p pl.next (m.visits pl.other.size pl.other.lo s) q) l r o v st
  | .handoff ..,_ => false
  | .more (.built _ _ _ _ l o p) (.built _ _ _ _ r u q) t k,st =>
    m.pairing.hands (p.copies m.pairing (k.resume m) q t) l.lead r.lead o u st
  | .more ..,_ => false

def agree (m : Match) (k : Pending) (t : Carried) (p q : Grow) (st : Seen) :=
  p.copies m.pairing (k.resume m) q t st

variable {t : Carried} {m : Match} {k : Pending} {p q : Grow} {st u : Seen}

theorem handoff {a b : Flow} {js pl st}
    (built : (match a,b with | .built ..,.built .. => true | _,_ => false) = true)
    (body : agree m (.handoff js pl a b) none a.fills b.fills (m.visits pl.size pl.lo st) = true) :
    follow m js a pl st b = true := by
  cases a <;> try cases built
  cases b <;> try cases built
  exact body

def childOk : Grow → Grow → Bool
  | .built _ _ w _ l _ _, .built _ _ w' _ l' _ _ =>
    l'.across == l.across && Bool.beq w'.isSome w.isSome
  | _,_ => false

theorem child (h : childOk p q = true)
    (body : agree m (.more p q t k) none p.child q.child st = true) :
    agree m k t p q st = true := by
  unfold childOk at h
  split at h <;> try contradiction
  rw [agree, Grow.copies]
  exact Bool.and_eq_true_iff.mpr ⟨h,body⟩

/-- The parent resumes after the child has handed over its bytes.
    In particular the hash result becomes a new pair of bound words. -/
def transfer (c : Pairing Seen) (st : Seen) (l r : Lead) (o v : Out) : Option Seen :=
  let s := c.wants (l.args ++ o.args) (r.args ++ v.args) st
  cond (decide (r = l.map (c.at_ s)) && (l.args ++ o.args).all (c.has s))
    (match o,v with
     | .close,.close => some s
     | .hash j,.hash j' => c.both s j j'
     | _,_ => none) none

theorem transfer_ok {c : Pairing Seen} {l r o v} {fin : Seen → Bool}
    (h : transfer c st l r o v = some u) (rest : fin u = true) :
    c.hands fin l r o v st = true := by
  unfold transfer at h
  obtain ⟨pre,h⟩ := of_cond h
  unfold Pairing.hands
  apply Bool.and_eq_true_iff.mpr
  refine ⟨pre, ?_⟩
  split at h <;> try contradiction
  · cases h; exact rest
  · simp only [h,Option.any_some]; exact rest

def resume (c : Pairing Seen) (st : Seen) : Grow → Grow → Option Seen
  | .built _ _ _ _ l o _, .built _ _ _ _ r v _ => transfer c st l.lead r.lead o v
  | _,_ => none

theorem resume_ok (h : resume m.pairing st p q = some u)
    (rest : agree m k t p.afterChild q.afterChild u = true) :
    Pending.resume m (.more p q t k) st = true := by
  unfold resume at h
  split at h <;> try contradiction
  rw [Pending.resume]
  exact transfer_ok h rest

def exit (c : Pairing Seen) (st : Seen) : Flow → Flow → Option Seen
  | .built _ _ _ l o _, .built _ _ _ r v _ => transfer c st l r o v
  | _,_ => none

theorem finish {js pl a b w} (h : exit m.pairing st a b = some w)
    (visits : m.visits pl.other.size pl.other.lo w = u)
    (rest : follow m js (a.onto true) pl.next u (b.onto true) = true) :
    Pending.resume m (.handoff js pl a b) st = true := by
  subst u
  unfold exit at h
  split at h <;> try contradiction
  rw [Pending.resume]
  exact transfer_ok h rest

/-- Carry facts across a retained guard between two buffer operations. -/
def guardStep (m : Match) (pl : Plan) (st : Seen) : Flow → Flow → Option Seen
  | .require i d _,.require j e _ =>
    let s := m.visits pl.size pl.lo st
    cond (!pl.skip && decide (d = e) && m.like s i j) (some (m.know 16 true i s)) none
  | _,_ => none

theorem guardStep_ok {js pl a b} (h : guardStep m pl st a b = some u)
    (rest : follow m js (a.onto true) pl.next u (b.onto true) = true) :
    follow m js a pl st b = true := by
  unfold guardStep at h
  split at h <;> try contradiction
  obtain ⟨pre,h⟩ := of_cond h
  simp only [Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq] at pre
  cases h
  simp only [follow,pre.1.1,pre.1.2,Match.remaining,pre.2,Bool.false_and,Bool.cond_false,
    decide_true,Bool.true_and,Bool.false_eq_true,ite_false,ite_true,Option.any_some]
  exact rest

def ends : Grow → Grow → Bool
  | .done _,.done _ => true
  | _,_ => false

theorem done (h : ends p q = true)
    (tail : k.resume m st = true) : agree m k none p q st = true := by
  unfold ends at h
  split at h <;> try contradiction
  exact tail

def enter (c : Pairing Seen) (st : Seen) : Grow → Grow → Option (Nat × Seen)
  | .loop h _ _ _ _,.loop h' _ _ _ _ =>
    let st := c.wants (h.count::h.xs) (h'.count::h'.xs) st
    let free := c.freed h.xs h'.xs st
    cond (decide (h'.count = c.at_ st h.count ∧ besides free h'.xs = (besides free h.xs).map (c.at_ st) ∧ h.js.Nodup ∧
        h'.js.Nodup ∧ h.js.length = h'.js.length) && c.has st h.count && (besides free h.xs).all (c.has st))
      (((c.both st h.i h'.i).bind (c.turns free h.js h'.js)).map (free,·)) none
  | _,_ => none

def ids : Grow → List Nat
  | .loop h .. => h.js
  | _ => []

def turn (p q : Grow) (n : Nat) : Carried := some (n,ids p,ids q)

/-- Match the extra facts introduced only inside a turn or a branch. -/
def within (c : Pairing Seen) (st : Seen) (yes : Bool) : Grow → Seen
  | .loop h .. => if yes then c.body st h else st
  | .fork i .. => c.arm st yes i
  | _ => st

theorem loop {n} (h : enter m.pairing st p q = some (n,u))
    (body : agree m k (turn p q n) p.inside q.inside (within m.pairing u true p) = true)
    (rest : agree m k t (p.onto true) (q.onto true) u = true) :
    agree m k t p q st = true := by
  unfold enter at h
  split at h <;> try contradiction
  obtain ⟨pre,h⟩ := of_cond h
  obtain ⟨v,hv,h⟩ := Option.map_eq_some_iff.mp h
  cases h
  rw [agree,Grow.copies]
  simp only [pre,hv,Option.any_some,Bool.true_and]
  exact Bool.and_eq_true_iff.mpr ⟨body,rest⟩

def fork (c : Pairing Seen) (s : Seen) : Grow → Grow → Option Seen
  | .fork i _ _,.fork j _ _ =>
    let st := c.wants [i] [j] s
    cond (decide (j = c.at_ st i) && c.has st i) (some st) none
  | _,_ => none

theorem fork_ok (h : fork m.pairing st p q = some u)
    (yes : agree m k t (p.onto true) (q.onto true) (within m.pairing u true p) = true)
    (no : agree m k t (p.onto false) (q.onto false) (within m.pairing u false p) = true) :
    agree m k t p q st = true := by
  unfold fork at h
  split at h <;> try contradiction
  obtain ⟨pre,h⟩ := of_cond h
  cases h
  rw [agree,Grow.copies]
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨pre,yes⟩,no⟩

def step (c : Pairing Seen) (s : Seen) : Grow → Grow → Option Seen
  | .require i d _,b@(.require i' d' _) =>
    let st := c.wants [i] [i'] s
    cond (!c.skips s i b && (decide (i' = c.at_ st i ∧ d' = d) && c.has st i)) (some (c.arm st true i)) none
  | .poke d i n _ x _,.poke d' i' n' _ x' _ =>
    let st := c.wants [i,x,n] [i',x',n'] s
    cond (decide (d' = d ∧ i' = c.at_ st i ∧ x' = c.at_ st x ∧ n' = c.at_ st n) && c.has st i && c.has st x) (some st) none
  | .put x _ _,.put x' _ _ =>
    let st := c.wants [x] [x'] s
    cond (decide (x' = c.at_ st x) && c.has st x) (some st) none
  | .under x _ _,.under x' _ _ =>
    let st := c.wants [x] [x'] s
    cond (decide (x' = c.at_ st x) && c.has st x) (some st) none
  | .write t x y _,.write t' x' y' _ =>
    let st := c.wants [x,y] [x',y'] s
    cond (decide (t' = t ∧ x' = c.at_ st x ∧ y' = c.at_ st y) && c.has st x && c.has st y) (some st) none
  | .raw off len _ _,.raw off' len' _ _ =>
    let st := c.wants [off,len] [off',len'] s
    cond (decide (off' = c.at_ st off ∧ len' = c.at_ st len) && c.has st off && c.has st len) (some st) none
  | .bytes off len _ _ _,.bytes off' len' _ _ _ =>
    let st := c.wants [off,len] [off',len'] s
    cond (decide (off' = c.at_ st off ∧ len' = c.at_ st len) && c.has st off && c.has st len) (some st) none
  | .part n x _ _ _,.part n' x' _ _ _ =>
    let st := c.wants [x] [x'] s
    cond (decide (n' = n ∧ x' = c.at_ st x) && c.has st x) (some st) none
  | .reply full len _ _ _,.reply full' len' _ _ _ =>
    let st := c.wants [len] [len'] s
    cond (decide (full' = full ∧ len' = c.at_ st len) && c.has st len) (some st) none
  | .read q j _,.read q' j' _ =>
    let st := c.wants q.args q'.args s
    cond (decide (q' = q.map (c.at_ st)) && q.args.all (c.has st)) (c.both st j j') none
  | .look q j _,.look q' j' _ =>
    let st := c.wants q.args q'.args s
    cond (decide (q' = q.map (c.at_ st)) && q.args.all (c.has st)) (c.both st j j') none
  | .said off j _,.said off' j' _ =>
    let st := c.wants [off] [off'] s
    cond (decide (off' = c.at_ st off) && c.has st off) (c.both st j j') none
  | .peek d i n _ j _,.peek d' i' n' _ j' _ =>
    let st := c.wants [i,n] [i',n'] s
    cond (decide (d' = d ∧ i' = c.at_ st i ∧ n' = c.at_ st n) && c.has st i) (c.both st j j') none
  | _,_ => none

theorem step_ok (h : step m.pairing st p q = some u)
    (rest : agree m k t (p.onto true) (q.onto true) u = true) : agree m k t p q st = true := by
  unfold step at h
  split at h <;> try contradiction
  · obtain ⟨pre,h⟩ := of_cond h
    obtain ⟨skip,matched⟩ := Bool.and_eq_true_iff.mp pre
    cases h
    rw [agree,Grow.copies,ite_eq_right (by intro eq; rw [eq] at skip; contradiction)]
    exact Bool.and_eq_true_iff.mpr ⟨matched,rest⟩
  all_goals
    obtain ⟨pre,h⟩ := of_cond h
    rw [agree,Grow.copies]
    apply Bool.and_eq_true_iff.mpr
    refine ⟨pre, ?_⟩
    first
    | cases h; exact rest
    | simp only [h, Option.any_some]; exact rest

/-- One checked span of sequential reads, writes or guards. -/
def advance (c : Pairing Seen) : Nat → Seen → Grow → Grow → Option Seen
  | 0,s,_,_ => some s
  | n+1,s,p,q => (step c s p q).bind fun v => advance c n v (p.onto true) (q.onto true)

def past : Nat → Grow → Grow
  | 0,p => p
  | n+1,p => past n (p.onto true)

/-- Find a bounded span for one advance equation. The kernel checks
    the selected span independently via advance_ok. -/
def span (c : Pairing Seen) (v : Seen) (a b : Grow) : Nat × Seen := Id.run do
  let mut cursor := v
  let mut count := 0
  for i in [:Obligation.bufferSteps] do
    let some w := step c cursor (past i a) (past i b) | break
    cursor := w
    count := i+1
  return (count,cursor)

theorem advance_ok {n} (h : advance m.pairing n st p q = some u)
    (rest : agree m k t (past n p) (past n q) u = true) : agree m k t p q st = true := by
  induction n generalizing st p q with
  | zero =>
    change some st = some u at h
    cases h
    exact rest
  | succ n ih =>
    rw [advance] at h
    obtain ⟨v,hv,h⟩ := Option.bind_eq_some_iff.mp h
    exact step_ok hv (ih h rest)

theorem visits_join {i a b : Nat} {mid : Seen}
    (first : m.visits a i st = mid) (last : m.visits b (i+a) mid = u) :
    m.visits (a+b) i st = u := by
  subst mid
  induction a generalizing i st with
  | zero => simpa [Match.visits] using last
  | succ a ih =>
    rw [Nat.succ_add,Match.visits]
    rw [Match.visits,Nat.add_succ,← Nat.succ_add] at last
    exact ih last

end BufferMatch
end Tarn.Tx.DAG
