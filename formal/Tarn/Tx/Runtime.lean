/- A runtime knows how many bytes follow its instructions. The checker for
   creation code and the one for arbitrary trailing arguments keep using
   Flow.checkWith, whose Way has no such bound. -/
import Tarn.Tx.Follows

namespace Tarn.Tx.DAG.Runtime
open Kernel

def way (l : Layout) (w : Witness) (code : List Nat) (base data : Nat) : Way :=
  {l.way w code base with suffix := some (l.image + data)}

/-- Follow the bounds on a method's arguments to its first open buffer.
    Each side of a choice after these tests can be
    checked in a declaration of its own. The second check is empty where
    the method goes straight to its buffer. -/
def check (g : Nodes) (w : Witness) (l : Layout) (code : List Nat) (data : Nat) (yes : Bool) :
    Flow → List Nat → CState → Bool
  | .require i bytes p,fs,s => (l.next w code s).any fun t =>
    (fork g w code t i).any fun (u,v) =>
      ((l.next w code v).any fun r => reverts w code r bytes) &&
      check g w l code data yes p (learn (bare g) 16 true i fs) u
  | .choose i a b,fs,s => (l.next w code s).any fun t =>
    (fork g w code t i).any fun (u,v) =>
      checkFrom none g w l code (cond yes a b) (learn (bare g) 16 yes i fs) (cond yes u v) none
  | .built base start b xs o p,fs,s => !yes ||
    (b.still || !o.still || p.deaf) && g.all wordy && w.low.all wordy && (begin g base start s).any fun t =>
      b.check g w code base (way l w code base data) (fun fs stop size t =>
        o.check g w code (atLit (xs.lies g w base stop size t)) (elem · fs) t fun r =>
          (shut r).any (checkFrom none g w l code p (kept g o.binds fs) · none))
        ⟨none,base+1,[]⟩ fs start (base+1) t none
  | p,fs,s => !yes || checkFrom none g w l code p fs s none

theorem check_ok {g w l code data} (v : Valid g w) (cd) (ex : Extra)
    (size : ex.image.length = l.image) (args : ex.args.length = data) :
    ∀ (p : Flow) fs s z k, check g w l code data true p fs s = true →
      check g w l code data false p fs s = true → (∀ e, z e → Low g cd e fs) →
      Resume w.low code cd ex s z (p.run g cd ex k)
  | p,fs,s,z,k,h,h',lo => by
    induction p generalizing fs s z <;> try exact checkFrom_ok (arms := none) v cd ex size (by simp) _ fs s none z k h lo (by simp)
    case require i bytes p ih =>
      simp only [check,Option.any_eq_true,Bool.and_eq_true] at h
      obtain ⟨t,hs,⟨u,r⟩,hf,⟨f,hv,hf'⟩,hp⟩ := h
      simp only [check,hs,hf,Option.any_some,Bool.and_eq_true] at h'
      exact next_ok v hs (fork_ok v hf (ih _ u _ hp h'.2 fun e he =>
        learn_ok v.given 16 _ i fs (lo e he.1) (by simp [he.2]))
        (next_ok v hv (reverts_ok v hf' cd ex _)))
    case choose i a b _ _ =>
      simp only [check,Option.any_eq_true,Bool.cond_true] at h
      obtain ⟨t,hs,⟨u,r⟩,hf,ha⟩ := h
      simp only [check,hs,hf,Option.any_some,Bool.cond_false] at h'
      exact next_ok v hs (fork_ok v hf
        (checkFrom_ok v cd ex size (by simp) a _ u none _ k ha
          (fun e he => learn_ok v.given 16 _ i fs (lo e he.1) (by simp [he.2])) (by simp))
        (checkFrom_ok v cd ex size (by simp) b _ r none _ k h'
          (fun e he => learn_ok v.given 16 _ i fs (lo e he.1) (by simp [he.2])) (by simp)))
    case built base start b xs o p _ =>
      simp only [check,Bool.not_true,Bool.false_or,Option.any_eq_true,Bool.and_eq_true] at h
      obtain ⟨⟨⟨quiet,gw⟩,lw⟩,t,ht,h⟩ := h
      intro e own m hz he hm
      have good : Way.Ok (way l w code base data) g w base code cd :=
        ⟨(way_ok (l := l) (base := base) v).go,(way_ok (l := l) (base := base) v).bad⟩
      refine begin_ok v gw lw ht (z := (e = ·)) (k := b.eval (value g cd) cd ex _) ?_ e own m rfl he hm
      refine Grow.check_ok v gw lw good b fs start (base+1) t _ _ h ?_ ?_ (by simp [way,size,args])
      · rintro _ ⟨_,rfl,rfl⟩
        exact ⟨low_fill gw (lo e hz),Nat.lt_succ_self _,rfl⟩
      intro d0 hd fs' stop n t z' hf le
      rw [← Out.eval_ret _ cd ex d0 _ o (fun d e2 => p.eval (value g cd) cd {ex with ret := d} k (refill e2 e.arr)) _ (fun st => ?_) fun _ => rfl]
      · intro e1 own1 m1 h1 he1 hm1 hh
        obtain ⟨⟨low,_⟩,_,bs,⟨_,rfl,rfl⟩,s'⟩ := le e1 h1
        refine Out.check_ok (ex := {ex with ret := d0}) v hf (fun _ m => low _ (elem_in m)) he1 hm1 (fun off len a n lies ho hn => ?_)
          fun d r hr st e2 own2 m2 s he2 hm2 _ => ?_
        · cases off <;> try contradiction
          cases ho
          exact Lead.lies_ok v gw lies he1 hm1 hh.1.1 hh.2.1 hn
        obtain ⟨u,hu,hp⟩ := Option.any_eq_true _ _ |>.mp hr
        exact shut_ok (z := (e2 = ·)) (a := e.arr) lw hu (z' := fun e => Low g cd e (kept g o.binds fs'))
          (by rintro _ rfl; exact low_fill gw (kept_ok low s))
          (checkFrom_ok (arms := none) v cd {ex with ret := d} size (by simp) p _ u none _ k hp (fun _ h => h) (by simp))
          e2 own2 m2 rfl he2 hm2
      · funext e2
        simp only [st,Bool.not_true,Bool.or_false,Bool.or_eq_true] at quiet
        rcases quiet with q | q
        · rw [hd q]
        · rw [deaf_eval _ _ _ _ p k q,deaf_eval _ _ _ _ p k q]

/-- The dispatch stops at the first mark. An inner mark for the rest of a
    call belongs to that method and can rely on its bounds. -/
def arms : List Arm → Nat → List Arm
  | (p,s)::xs,0 => (p,s)::arms xs p.methods.length
  | _::xs,n+1 => arms xs n
  | [],_ => []

def side (g : Nodes) (w : Witness) (l : Layout) (code : List Nat) (data : Nat) (yes : Bool) (x : Arm) :=
  x.1.hands true && check g w l code data yes (x.1.splice .pass) [] x.2

def method (g : Nodes) (w : Witness) (l : Layout) (code : List Nat) (data : Nat) (x : Arm) :=
  side g w l code data true x && side g w l code data false x

theorem both {g w l code data} {xs : List Arm}
    (yes : xs.all (side g w l code data true) = true)
    (no : xs.all (side g w l code data false) = true) :
    xs.all (method g w l code data) = true :=
  List.all_eq_true.mpr fun x h => Bool.and_eq_true_iff.mpr ⟨List.all_eq_true.mp yes x h,List.all_eq_true.mp no x h⟩

/-- Prove the dispatch and its methods separately, all with the same suffix. -/
theorem runs {a : Entry} {w l code data arms} (v : Valid a.nodes w)
    (table : checkWith (some arms) a.nodes w l code a.body (cut 0 []) none = true)
    (methods : arms.all (method a.nodes w l code data) = true)
    (image args : List Nat) (size : image.length = l.image) (words : args.length = data) (cd pre) :
    Runs cd pre (code ++ (image ++ args)) (a.runWith image args cd pre) := by
  refine checkWith_ok v cd ⟨[],image,args⟩ size ?_ _ _ none (fun _ => True) (fun _ _ => .halts) table (by simp)
    Kernel.noEnv pre ⟨0,[],fun _ => 0⟩ trivial (fun _ => Nat.zero_lt_succ _) ⟨rfl,trivial,memOk_nil' _⟩
  intro as h x hx d z k
  cases h
  have step := List.all_eq_true.mp methods x hx
  simp only [method,side,Bool.and_eq_true] at step
  obtain ⟨⟨hands,ok⟩,_,other⟩ := step
  have run := check_ok v cd ⟨d,image,args⟩ size words _ [] _ z k ok other fun _ _ => .nil
  unfold Flow.run at run
  rw [splice_eval _ _ .pass _ _ _ hands] at run
  exact run

/-- What the runtime proof gives for any image and data of the checked sizes. -/
structure Checked (a : Entry) (code : List Nat) (imageSize dataSize : Nat) : Prop where
  runs : ∀ image args : List Nat, image.length = imageSize → args.length = dataSize →
    ∀ cd pre, Runs cd pre (code ++ (image ++ args)) (a.runWith image args cd pre)

theorem checked {a b c : Entry} {w l code data xs listed} (bytes : code = listed)
    (same : b.Same a) (tidy : c.Same b) (v : Valid c.nodes w)
    (table : checkWith (some xs) c.nodes w l code c.body (cut 0 []) none = true)
    (methods : xs.all (method c.nodes w l code data) = true) :
    Checked a listed l.image data := by
  subst listed
  constructor
  intro image args size words cd pre
  rw [← same image args,← tidy image args]
  exact runs v table methods image args size words cd pre

theorem verified {a : Entry} {src code m} (eq : src = a.run) (ok : Checked a code m 0) (size : m = 0)
    (cd pre) : Runs cd pre code (src cd pre) := by
  subst src
  have h := ok.runs [] [] size.symm rfl cd pre
  rwa [List.append_nil,List.append_nil] at h

/-- info: 'Tarn.Tx.DAG.Runtime.checked' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms checked

theorem next {i : Nat} {xs : List Arm} {f : Arm → Bool}
    (first : ((xs.drop i).take 1).all f = true) (rest : (xs.drop (i+1)).all f = true) :
    (xs.drop i).all f = true := by
  rw [← List.drop_drop] at rest
  rw [← List.take_append_drop 1 (xs.drop i),List.all_append,first,rest]
  rfl

end Tarn.Tx.DAG.Runtime
