/- Closed ordered entries. A span is a proposal indexed by the absolute
   start PC. The source carries no layout or witness information. -/
import Tarn.Tx.Control
import Tarn.Tx.Counted
import Tarn.Tx.Copy

namespace Tarn.Tx.DAG
open Kernel

private local instance : Modulus P := ⟨by decide, by decide⟩

inductive Flow where
  | read (q : Read) (id : Nat) (next : Flow)
  | write (temp : Bool) (key val : Nat) (next : Flow)
  | log (data topics : List Nat) (next : Flow)
  | branch (cond : Nat) (yes no rest : Flow)
  | require (cond : Nat) (data : List Nat) (next : Flow)
  | revert (data : List Nat)
  | choose (cond : Nat) (yes no : Flow)
  | method (body : Flow)
  | pass
  | buffer (dyn : Bool) (xs : List Nat)
  | finish (xs : List Nat)
  /-- Word `i` after the code and the image becomes word `j`. -/
  | arg (i j : Nat) (next : Flow)
  /-- Return the image and then words `xs`. -/
  | deploy (xs : List Nat)
  deriving Repr, DecidableEq

structure Entry where
  nodes : Nodes
  body : Flow

def Flow.eval (v : Kernel.Env → Nat → Nat) (cd : TxCall) (ex : Extra) : Flow → Tail → Tail
  | .read q j p,k => fun e s =>
    eval v cd ex p k (bindWord e j (q.get cd s ex (v e))) s
  | .write temp x y p,k => fun e s =>
    if cd.static then .halts else eval v cd ex p k e (update temp s (v e x) (v e y))
  | .log d ts p,k => fun e s =>
    if cd.static then .halts else eval v cd ex p k e
      (s.emit ⟨ts.map (v e),wordsBytes (d.map (v e))⟩)
  | .branch i a b p,k => fun e s =>
    let next := eval v cd ex p k
    if v e i = 0 then eval v cd ex b next e s else eval v cd ex a next e s
  | .require i data p,k => fun e s =>
    if v e i = 0 then .reverts data else eval v cd ex p k e s
  | .revert data,_ => fun _ _ => .reverts data
  | .choose i a b,k => fun e s =>
    if v e i = 0 then eval v cd ex b k e s else eval v cd ex a k e s
  | .method p,k => eval v cd ex p k
  | .pass,k => k
  | .buffer dyn xs,_ => fun e s => .pure (response dyn cd.toCall (xs.map (v e))) s
  | .finish xs,_ => fun e s => .pure (xs.map (v e)) s
  | .arg i j p,k => fun e s => eval v cd ex p k (bindWord e j (wordAt ex.args i)) s
  | .deploy xs,_ => fun e s => Tx.deploy ex.image (xs.map (v e)) cd s

def Flow.run (g : Nodes) (cd : TxCall) := Flow.eval (value g cd) cd

def Entry.runWith (a : Entry) (image args : List Nat) : Tx (List Nat) := fun cd s =>
  a.body.run a.nodes cd ⟨[],image,args⟩ (fun _ _ => .halts) Kernel.noEnv s

/-- An entry whose code is all of the account's. -/
def Entry.run (a : Entry) : Tx (List Nat) := a.runWith [] []

structure Layout where
  spans : Trie Span
  joins : Trie CState := .nil
  /-- How many bytes of image follow the code. -/
  image : Nat := 0

abbrev Spans := List (Nat × Span)

abbrev Joins := List (Nat × CState)

def layout (xs : Spans) (js : Joins := []) (image : Nat := 0) : Layout :=
  ⟨xs.foldl (fun t x => t.put (x.1+1) x.1 x.2) .nil,
   js.foldl (fun t x => t.put (x.1+1) x.1 x.2) .nil,image⟩

def Layout.next (l : Layout) (w : Witness) (code : List Nat) (s : CState) : Option CState :=
  (l.spans.get s.pc).bind (advance w.graph code s)

def finish (g : Nodes) (w : Witness) (code : List Nat) (s : CState) (xs : List Nat) :=
  match s.tags with
  | .lit off :: .lit len :: _ =>
    decide (opcode code s.pc = some (Tx.Op.base .ret,s.pc+1) ∧ len = 32 * xs.length) &&
    allBelowB g.length xs && checkOuts P (bare w.low) s.mem off (xs.map w.atN)
  | _ => false

theorem finish_ok {g w code s xs} (v : Valid g w)
    (h : finish g w code s xs = true) (cd ex z) :
    Resume w.low code cd ex s z fun e own => .pure (xs.map (value g cd e)) own := by
  intro e own m _ he hm
  simp only [finish,opcode_eq] at h
  split at h <;> try contradiction
  rename_i off len ts tags
  simp only [Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨dec,rfl⟩,lt⟩,ok⟩ := h
  replace dec := ex.fetch dec
  have mem := checkOuts_sound v.low hm.2.2 _ _ ok
  rw [List.length_map,refs v cd e he xs lt] at mem
  have stack := hm.2.1
  rw [tags] at stack
  obtain ⟨a,as,eq,ha,hs⟩ := rel_cons stack
  obtain ⟨b,bs,rfl,hb,_⟩ := rel_cons hs
  change a = off at ha
  change b = 32 * xs.length at hb
  subst a b
  refine ⟨1,?_⟩
  simp only [segment,step,hm.1,dec,execute,baseStep,execI,eq]
  rw [Nat.mul_mod_right,ite_eq_left rfl,Nat.mul_div_cancel_left _ (by decide : 0 < 32),mem]
  rfl

-- The stock revert checker reads the literal bytes from the actual
-- memory tags, including unaligned tails such as Panic(uint256).
def reverts (w : Witness) (code : List Nat) (s : CState) (data : List Nat) :=
  decide (opcode code s.pc = some (.base .revert,s.pc+1) ∧
    crevert (context w.graph [0xfd] 1) {s with pc := 0} = some data)

theorem reverts_ok {g w code s data} (v : Valid g w)
    (h : reverts w code s data = true) (cd ex z) :
    Resume w.low code cd ex s z fun _ _ => .reverts data := by
  intro e own m _ _ hm
  obtain ⟨dec,hc⟩ := of_decide_eq_true h
  rw [opcode_eq] at dec
  replace dec := ex.fetch dec
  have valid : CtxOk w.low (context w.graph [0xfd] 1) := ⟨v.low.graph,rfl⟩
  have last := crevert_sound (s := {s with pc := 0}) (m := {m with pc := 0}) (μ := P) (cd := cd.toCall)
    (L := Kernel.noLoops) (env := e) valid ⟨rfl,hm.2⟩ hc
  change execI cd.toCall [0xfd] .revert 1 {m with pc := 0} = _ at last
  refine ⟨1,?_⟩
  simp only [segment,step,hm.1,dec,execute,baseStep,baseRet]
  have same : execI cd.toCall (ex.full code) .revert (s.pc+1) m = .done (.reverts data) := last
  rw [same]
  rfl

-- A terminal arm may jump to the common return. Keep the complete
-- incoming stack, dropping just the destination and scratch memory.
def jump (s : CState) : Option CState :=
  match s.tags with
  | .lit d :: ts => some (cut d ts)
  | _ => none

def exitOk (g : Nodes) (w : Witness) (l : Layout) (code : List Nat) (t : CState) (xs : List Nat) :=
  finish g w code t xs || (jump t).any fun j =>
    pass code t j && (l.next w code j).any fun r => finish g w code r xs

abbrev Arm := Flow × CState

def methodOk (arms : Option (List Arm)) (p : Flow) (s : CState) (goal : Option CState)
    (body : Unit → Bool) : Bool :=
  match arms with
  | none => body ()
  | some as => goal.isNone && decide ((p,s) ∈ as)

def checkWith (arms : Option (List Arm)) (g : Nodes) (w : Witness) (l : Layout) (code : List Nat) : Flow → CState → Option CState → Bool
  | .require i data p, s, goal => (l.next w code s).any fun t =>
      (fork g w code t i).any fun (u,v) =>
        ((l.next w code v).any fun r => reverts w code r data) && checkWith arms g w l code p u goal
  | .revert data, s, _ => (l.next w code s).any fun t => reverts w code t data
  | .choose i a b, s, goal => (l.next w code s).any fun t =>
      (fork g w code t i).any fun (u,v) =>
        checkWith arms g w l code a u goal && checkWith arms g w l code b v goal
  | .method p, s, goal => methodOk arms p s goal fun _ => checkWith arms g w l code p s goal
  | .read q j p, s, goal => ((l.next w code s).bind fun t => load g w code t q j).any (checkWith arms g w l code p · goal)
  | .write temp x y p, s, goal =>
    ((l.next w code s).bind fun t => store g w code t temp x y).any (checkWith arms g w l code p · goal)
  | .log d ts p, s, goal =>
    ((l.next w code s).bind fun t => record g w code t d ts).any (checkWith arms g w l code p · goal)
  | .branch i a b p, s, goal =>
    (l.next w code s).any fun t =>
      (fork g w code t i).any fun (u,v) =>
        (l.joins.get t.pc).any fun j =>
          checkWith arms g w l code a u (some j) && checkWith arms g w l code b v (some j) &&
          checkWith arms g w l code p j goal
  | .pass, s, goal => goal.any fun j => (l.next w code s).any fun t => pass code t j
  | .buffer dyn xs, s, _ => (l.next w code s).any fun t => counted g w code t dyn xs
  | .finish xs, s, _ => (l.next w code s).any fun t => exitOk g w l code t xs
  | .arg i j p, s, goal =>
    ((l.next w code s).bind fun t => arg w code t l.image i j).any (checkWith arms g w l code p · goal)
  | .deploy xs, s, _ => (l.next w code s).any fun t => installs g w code t l.image xs

theorem next_ok {g w l code s t k cd ex z} (v : Valid g w)
    (h : Layout.next l w code s = some t) (next : Resume w.low code cd ex t z k) :
    Resume w.low code cd ex s z k := by
  obtain ⟨b,_,hb⟩ := Option.bind_eq_some_iff.mp h
  exact fun e own m hz he hm => advance_ok (x := w.graph) (g := w.low) v.low.graph hb _ hm (fun _ => next e own _ hz he)

abbrev check := checkWith none

theorem checkWith_ok {arms g w l code} (v : Valid g w) (cd) (ex : Extra) (size : ex.image.length = l.image)
    (known : ∀ as, arms = some as → ∀ a ∈ as, ∀ z k,
      Resume w.low code cd ex a.2 z (a.1.run g cd ex k)) :
    ∀ p s goal z k, checkWith arms g w l code p s goal = true →
      (∀ t, goal = some t → Resume w.low code cd ex t z k) →
      Resume w.low code cd ex s z (p.run g cd ex k)
  | .require i data p,s,goal,z,k,h,hk => by
    simp only [checkWith,Option.any_eq_true,Bool.and_eq_true] at h
    obtain ⟨t,hs,⟨u,r⟩,hf,⟨f,hv,hf'⟩,hp⟩ := h
    exact next_ok v hs (fork_ok v hf (checkWith_ok v cd ex size known p u goal z k hp hk)
      (next_ok v hv (reverts_ok v hf' cd ex z)))
  | .revert data,s,_,z,_,h,_ => by
    simp only [checkWith,Option.any_eq_true] at h
    obtain ⟨t,hs,ht⟩ := h
    exact next_ok v hs (reverts_ok v ht cd ex z)
  | .choose i a b,s,goal,z,k,h,hk => by
    simp only [checkWith,Option.any_eq_true,Bool.and_eq_true] at h
    obtain ⟨t,hs,⟨u,r⟩,hf,ha,hb⟩ := h
    exact next_ok v hs (fork_ok v hf (checkWith_ok v cd ex size known a u goal z k ha hk)
      (checkWith_ok v cd ex size known b r goal z k hb hk))
  | .method p,s,goal,z,k,h,hk => by
    rw [checkWith] at h
    unfold methodOk at h
    split at h
    · exact checkWith_ok v cd ex size known p s goal z k h hk
    · rename_i as
      exact known as rfl (p,s) (of_decide_eq_true (Bool.and_eq_true_iff.mp h).2) z k
  | .read q j p,s,goal,z,k,h,hk => by
    simp only [checkWith,Option.any_eq_true,Option.bind_eq_some_iff] at h
    obtain ⟨u,⟨t,hs,ht⟩,hp⟩ := h
    exact next_ok v hs (load_ok v ht (checkWith_ok v cd ex size known p u goal z k hp hk))
  | .write temp x y p,s,goal,z,k,h,hk => by
    simp only [checkWith,Option.any_eq_true,Option.bind_eq_some_iff] at h
    obtain ⟨u,⟨t,hs,ht⟩,hp⟩ := h
    exact next_ok v hs (store_ok v ht (checkWith_ok v cd ex size known p u goal z k hp hk))
  | .log d ts p,s,goal,z,k,h,hk => by
    simp only [checkWith,Option.any_eq_true,Option.bind_eq_some_iff] at h
    obtain ⟨u,⟨t,hs,ht⟩,hp⟩ := h
    exact next_ok v hs (record_ok v ht (checkWith_ok v cd ex size known p u goal z k hp hk))
  | .branch i a b p,s,goal,z,k,h,hk => by
    simp only [checkWith,Option.any_eq_true,Bool.and_eq_true] at h
    obtain ⟨t,hs,⟨u,r⟩,hf,j,_,⟨ha,hb⟩,hp⟩ := h
    have join := checkWith_ok v cd ex size known p j goal z k hp hk
    exact next_ok v hs (fork_ok v hf
      (checkWith_ok v cd ex size known a u (some j) z _ ha (by rintro _ ⟨⟩; exact join))
      (checkWith_ok v cd ex size known b r (some j) z _ hb (by rintro _ ⟨⟩; exact join)))
  | .pass,s,goal,z,k,h,hk => by
    simp only [checkWith,Option.any_eq_true] at h
    obtain ⟨j,hj,t,hs,ht⟩ := h
    exact next_ok v hs (pass_ok ht (hk j hj))
  | .buffer dyn xs,s,_,z,_,h,_ => by
    simp only [checkWith,Option.any_eq_true] at h
    obtain ⟨t,hs,ht⟩ := h
    exact next_ok v hs (counted_ok v ht cd ex)
  | .finish xs,s,_,z,_,h,_ => by
    simp only [checkWith,Option.any_eq_true] at h
    obtain ⟨t,hs,ht⟩ := h
    simp only [exitOk,Bool.or_eq_true,Option.any_eq_true,Bool.and_eq_true] at ht
    rcases ht with ok|⟨j,_,hj,r,hr',ok⟩
    · exact next_ok v hs (finish_ok v ok cd ex z)
    · exact next_ok v hs (pass_ok hj (next_ok v hr' (finish_ok v ok cd ex z)))
  | .arg i j p,s,goal,z,k,h,hk => by
    simp only [checkWith,Option.any_eq_true,Option.bind_eq_some_iff] at h
    obtain ⟨u,⟨t,hs,ht⟩,hp⟩ := h
    exact next_ok v hs (arg_ok v size ht (checkWith_ok v cd ex size known p u goal z k hp hk))
  | .deploy xs,s,_,z,_,h,_ => by
    simp only [checkWith,Option.any_eq_true] at h
    obtain ⟨t,hs,ht⟩ := h
    exact next_ok v hs (installs_ok v size ht)

theorem check_ok {g w l code} (v : Valid g w) (cd) (ex : Extra) (size : ex.image.length = l.image) :
    ∀ p s goal z k, check g w l code p s goal = true →
      (∀ t, goal = some t → Resume w.low code cd ex t z k) →
      Resume w.low code cd ex s z (p.run g cd ex k) :=
  checkWith_ok v cd ex size (by simp)

def accepts (a : Entry) (w : Witness) (l : Layout) (code : List Nat) :=
  upper a.nodes w && decide (l.image = 0) && check a.nodes w l code a.body ⟨0,[],[]⟩ none

theorem verified {a w l code} (h : accepts a w l code = true) (cd pre) :
    Runs cd pre code (a.run cd pre) := by
  simp only [accepts,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨u,size⟩,c⟩ := h
  have run := check_ok (upper_ok u) cd {} size.symm _ _ none 0 (fun _ _ => .halts) c (by simp) Kernel.noEnv pre
    ⟨0,[],fun _ => 0⟩ rfl (fun _ => Nat.zero_lt_succ _) ⟨rfl,trivial,memOk_nil' _⟩
  rwa [Extra.full_ret] at run

theorem verifiedSource {f : Tx (List Nat)} {a : Entry} {w l code} (eq : f = a.run)
    (ok : accepts a w l code = true) (cd pre) : Runs cd pre code (f cd pre) := by
  subst f
  exact verified ok cd pre

end Tarn.Tx.DAG
