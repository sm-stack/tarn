/- Decompose the existing returning array checker at the zero fill and at
   each call. Every cut is checked against the original ordered body. -/
import Tarn.Tx.ArrayCaller

namespace Tarn.Tx.Procedure.ArrayCall
open DAG Kernel

structure Window where
  base : Nat
  top : Nat
  slot : Nat
  count : Nat
  lead : Lead
  out : DAG.Out
  tail : Flow

def Window.bound (a : Window) := a.base + 32*a.count + 1

def Window.stage (a : Window) (x : Spot) : Stage := ⟨x.1,a.top,a.bound,x.2⟩

def Window.up (a : Window) : Stand := ⟨none,a.bound,[]⟩

def Window.runs (a : Window) (g : Nodes) (w : Witness) (l : Layout) (code : List Nat)
    (calls : List Interval) (p : Grow) (x : Spot) :=
  windows g w l code a.base a.top a.slot a.count a.lead a.out a.tail calls p x.1 x.2

def Plan.openBuffer (plan : Plan) (g : Nodes) (w : Witness) (l : Layout) (code : List Nat) :
    Flow → Option (Window × Grow × Spot)
  | .built base start (.loop h top pace turn rest) xs o p =>
    if nodeAt g h.count = some (.num plan.count) then do
      let s ← begin g base start plan.entry
      let t ← zeroLoop g w code base (l.way w code base) h top pace turn ⟨none,base+1,[]⟩ [] start (base+1) s
      return (⟨base,top,h.i,plan.count,xs,o,p⟩,rest,filledFacts g h [],t)
    else none
  | _ => none

def Plan.start (plan : Plan) (e : DAG.Entry) (w : Witness) (l : Layout) (code : List Nat) :=
  plan.openBuffer e.nodes w l code (e.body.drop plan.prefixSteps)

def Plan.front (plan : Plan) (e : DAG.Entry) (w : Witness) (l : Layout) (code : List Nat) :=
  decide (l.image = 0 ∧ l.data = some 0) && e.nodes.all wordy && w.low.all wordy &&
  (e.body.take plan.prefixSteps).still &&
  checkWith none e.nodes w l code (e.body.take plan.prefixSteps) (cut 0 []) (some plan.entry)

theorem Plan.assemble {plan : Plan} {e w l code} {a : Window} {p x}
    (front : plan.front e w l code = true)
    (start : plan.start e w l code = some (a,p,x))
    (run : a.runs e.nodes w l code plan.calls p x = true) : plan.check e w l code = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨front,?_⟩
  unfold Plan.start Plan.openBuffer at start
  split at start <;> try contradiction
  rename_i eq
  rw [eq,Plan.opening]
  split at start <;> try contradiction
  rename_i num
  obtain ⟨s,init,start⟩ := Option.bind_eq_some_iff.mp start
  obtain ⟨t,step,start⟩ := Option.bind_eq_some_iff.mp start
  cases start
  simp only [num,decide_true,init,step,Option.any_some,Bool.true_and]
  exact run

structure Cut where
  before : Grow
  body : Grow
  after : Grow

def Window.splitAt (a : Window) (c : Interval) (rest : Grow) : Option Cut := do
  let (before,mid) ← rest.splitAt a.top c.skip
  let (body,after) ← mid.splitAt a.top c.steps
  return ⟨before,body,after⟩

def Cut.safe (b : Cut) (a : Window) (c : Interval) (g : Nodes) :=
  decide (a.count = c.site.count ∧ c.site.header < W ∧ a.slot ∉ b.before.binds ∧ a.slot ∉ b.body.binds) &&
  b.before.still && b.after.deaf && (g.take (a.top+1)).all (avoids b.before.binds)

def Cut.arrive (b : Cut) (a : Window) (r : Site) (g : Nodes) (w : Witness) (code : List Nat)
    (fs : List Nat) (stop : Stop) (_ : Nat) (t : CState) : Option Spot := do
  if stop = (a.top : Stop) then
    return (kept g b.body.binds fs,← r.after g w code b.body t)
  else none

def Cut.resume (b : Cut) (a : Window) (r : Site) (g : Nodes) (w : Witness) (code : List Nat)
    (y : Spot) (fs : List Nat) (stop : Stop) (size : Nat) (t : CState) :=
  decide (b.arrive a r g w code fs stop size t = some y)

theorem Window.step {a : Window} {g w l code c cs rest x y} {b : Cut}
    (split : a.splitAt c rest = some b) (safe : b.safe a c g = true)
    (site : c.site.valid g code a.base a.top a.slot b.body = true)
    (pre : grows g w l code a.base (b.resume a c.site g w code y) a.up none b.before (a.stage x) = true)
    (post : a.runs g w l code cs b.after y = true) :
    a.runs g w l code (c::cs) rest x = true := by
  unfold Window.splitAt at split
  obtain ⟨⟨before,mid⟩,left,split⟩ := Option.bind_eq_some_iff.mp split
  obtain ⟨⟨body,after⟩,right,split⟩ := Option.bind_eq_some_iff.mp split
  cases split
  simp only [Window.runs,windows,left,Option.any_some,right]
  refine Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨safe,site⟩,?_⟩
  refine before.check_mono (fin := Cut.resume ⟨before,body,after⟩ a c.site g w code y)
    (fun fs stop size t ok => ?_) _ _ _ _ _ _ pre
  have h := of_decide_eq_true ok
  unfold Cut.arrive at h
  split at h <;> try contradiction
  rename_i eq
  obtain ⟨u,jump,h⟩ := Option.bind_eq_some_iff.mp h
  cases h
  simp only [eq,decide_true,jump,Option.any_some,Bool.true_and]
  exact post

def Window.finish (a : Window) (g : Nodes) (w : Witness) (l : Layout) (code : List Nat) :=
  finishFlow g w l code a.base a.lead a.out a.tail

theorem Window.last {a : Window} {g w l code rest x} (quiet : a.tail.deaf = true)
    (post : grows g w l code a.base (a.finish g w l code) a.up none rest (a.stage x) = true) :
    a.runs g w l code [] rest x = true := by
  rw [Window.runs,windows]
  exact Bool.and_eq_true_iff.mpr ⟨quiet,post⟩

def Site.layout (r : Site) := DAG.layout r.spans r.joins 0 r.sites (some 0)

def Site.cursor (r : Site) (a : Window) := (numbering r.names).move a.top

def Site.args (r : Site) := (r.params.map (numbering r.names).move).map r.words.atN

def Site.localBody (r : Site) (b : Grow) := b.map (numbering r.names).move

def Site.bound (r : Site) := r.home + 32*r.count + 1

def Site.stage (r : Site) (a : Window) : Stage :=
  ⟨[],r.cursor a,r.bound,cut r.start (.lit r.done_ :: r.args.map Tag.is)⟩

def Site.up (r : Site) : Stand := ⟨none,r.bound,[]⟩

def Site.framed (r : Site) (a : Window) (localCode : List Nat) (p : Grow) :=
  wrapper r.nodes r.words r.layout localCode r.home r.count (r.cursor a) r.start r.done_ p r.args

theorem Site.assemble {a : Window} {g code body} {r : Site} {p localCode}
    (boundary : r.boundary g code a.base a.top a.slot body = true)
    (projection : r.projection g a.slot body = true) (carries : r.carries a.slot body = true)
    (rename : r.localBody body = p) (bytes : localCode = r.target)
    (entry : r.framed a localCode p = true)
    (run : grows r.nodes r.words r.layout localCode r.home (finish localCode r.done_ (r.cursor a))
      r.up none p (r.stage a) = true) : r.valid g code a.base a.top a.slot body = true := by
  subst p localCode
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
    ⟨Bool.and_eq_true_iff.mpr ⟨boundary,projection⟩,carries⟩,Bool.and_eq_true_iff.mpr ⟨entry,run⟩⟩

end Tarn.Tx.Procedure.ArrayCall
