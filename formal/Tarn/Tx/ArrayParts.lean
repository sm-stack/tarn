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

def Plan.ready (plan : Plan) (e : DAG.Entry) (w : Witness) (l : Layout) :=
  decide (l.image = 0 ∧ l.data = some 0) && e.nodes.all wordy && w.low.all wordy &&
  (e.body.take plan.prefixSteps).still && copies false 0 plan.calls

theorem Plan.assemble {plan : Plan} {e w l code} {a : Window} {p x}
    (ready : plan.ready e w l = true)
    (front : checkIn none e.nodes w l code (e.body.take plan.prefixSteps) [] (cut 0 []) (some plan.entry) none = true)
    (start : plan.start e w l code = some (a,p,x))
    (run : a.runs e.nodes w l code plan.calls p x = true) : plan.check e w l code = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨Bool.and_eq_true_iff.mpr ⟨ready,front⟩,?_⟩
  unfold Plan.start Plan.openBuffer at start
  split at start <;> try contradiction
  rename_i eq
  simp only [eq,Plan.openingWith]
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
  simp only [Window.runs,windows,passages,List.headD,ite_self,Local.windows,left,Option.any_some,right]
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

/-- The roots and each range of their dependencies use the same
    membership set. The join checks that it describes the supplied IDs. -/
def Site.covers (r : Site) (set : Nat) (body : Grow) :=
  (operands body).any fun ids => (ids ++ r.params).all (usedBy set)

def Site.rows (r : Site) (src dst : DAG.Graph) (slot set : Nat) :=
  r.used.map (projectedRow ⟨slot,r.count⟩ src.bare.node dst.bare.node r.copy r.header set r.names)

theorem Site.projectAt_ok {r : Site} {src dst : DAG.Graph} {g slot body set}
    (a : src.Valid g) (b : dst.Valid r.nodes) (eq : members r.used = set)
    (roots : r.covers set body = true) (rows : (r.rows src dst slot set).all id = true) :
    r.projection g slot body = true := by
  subst set
  unfold Site.rows at rows
  rw [checkedNodes a,checkedNodes b,List.all_map] at rows
  unfold Site.covers at roots
  unfold Site.projection
  cases h : operands body with
  | none => simp [h] at roots
  | some ids =>
    rw [h] at roots
    exact Bool.and_eq_true_iff.mpr ⟨roots,rows⟩

/-- A range can end inside PUSH data. Its result is the number of
    bytes the next range must skip before decoding an instruction. -/
def scan : List Nat → Nat → Nat → Option Nat
  | _,skip,0 => some skip
  | [],_,_+1 => none
  | _::xs,skip+1,n+1 => scan xs skip n
  | op::xs,0,n+1 => match EVM.decode (op::xs) with
    | some (.sload,_) | some (.tload,_) | some (.selfbalance,_) => none
    | _ => scan xs (EVM.dataLen op) n

theorem scan_ok {code skip n next} (h : scan code skip n = some next)
    (tail : EVM.Satellite.independent (code.drop n) next = true) :
    EVM.Satellite.independent code skip = true := by
  induction n generalizing code skip with
  | zero => rw [scan] at h; cases h; exact tail
  | succ n ih =>
    cases code with
    | nil => cases h
    | cons op xs =>
      cases skip with
      | succ skip => rw [scan] at h; exact ih (code := xs) (skip := skip) h tail
      | zero =>
        rw [scan] at h
        rw [EVM.Satellite.independent]
        split at h <;> simp_all only [List.drop_succ_cons,reduceCtorEq]

/-- Apart from the independent-code check the wrapper inspects only
    whether the deployed image is empty. -/
theorem Site.crossing_ok {r : Site} {code base}
    (image : EVM.Satellite.independent r.target 0 = true)
    (nonempty : r.target ≠ [])
    (stub : crossing code [0] r.pc base r.count r.addr r.copy r.params.length r.reuse = true) :
    crossing code r.target r.pc base r.count r.addr r.copy r.params.length r.reuse = true := by
  simp only [crossing,Bool.and_eq_true,decide_eq_true_eq] at stub ⊢
  exact ⟨⟨⟨stub.1.1.1,stub.1.1.2.1,nonempty⟩,image⟩,stub.2⟩

theorem Site.boundary_ok {r : Site} {g : Nodes} {code base top slot body}
    (safe : (Length.mk slot r.count).safe body = true)
    (call : crossing code r.target r.pc base r.count r.addr r.copy r.params.length r.reuse = true)
    (dest : EVM.isDest code r.pc = true) (back : EVM.isDest code r.back = true)
    (stable : (g.take (top+1)).all (avoids body.binds) = true) :
    r.boundary g code base top slot body = true := by
  simp only [Site.boundary,safe,call,dest,back,stable,Bool.and_self]

def Site.cursor (r : Site) (a : Window) := r.names.move a.top

def Site.args (r : Site) := (r.params.map r.names.move).map r.words.atN

def Site.localBody (r : Site) (b : Grow) := b.map r.names.move

def Site.bound (r : Site) := r.home + 32*r.count + 1

def Site.stage (r : Site) (a : Window) : Stage :=
  ⟨[],r.cursor a,r.bound,cut r.start (.lit r.done_ :: r.args.map Tag.is)⟩

def Site.up (r : Site) : Stand := ⟨none,r.bound,[]⟩

def Site.framed (r : Site) (a : Window) (p : Grow) :=
  wrapper r.nodes r.words r.layout r.target r.home r.count (r.cursor a) r.start r.done_ p r.args

theorem Site.assemble {a : Window} {g code body} {r : Site} {p}
    (boundary : r.boundary g code a.base a.top a.slot body = true)
    (projection : r.projection g a.slot body = true) (carries : r.carries a.slot body = true)
    (rename : r.localBody body = p)
    (entry : r.framed a p = true)
    (run : grows r.nodes r.words r.layout r.target r.home (finish r.target r.done_ (r.cursor a))
      r.up none p (r.stage a) = true) : r.valid g code a.base a.top a.slot body = true := by
  subst p
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
    ⟨Bool.and_eq_true_iff.mpr ⟨boundary,projection⟩,carries⟩,Bool.and_eq_true_iff.mpr ⟨entry,run⟩⟩

end Tarn.Tx.Procedure.ArrayCall

namespace Tarn.Tx.Procedure.ArrayCall.Local
open DAG Kernel

def Cut.resume (b : Cut) (a : Window) (r : Site) (g : Nodes) (w : Witness) (code : List Nat)
    (y : Spot) (fs : List Nat) (stop : Stop) (size : Nat) (t : CState) :=
  decide (b.arrive a r g w code fs stop size t = some y)

theorem Window.step {a : Window} {g w l code fin skip steps r more p fs s mid y} {b : Cut}
    (left : Grow.splitAt a.top skip p = some (b.before,mid))
    (right : mid.splitAt a.top steps = some (b.body,b.after))
    (safe : b.safe a r g l p = true)
    (site : r.valid g code a.base a.top a.slot b.body = true)
    (pre : b.before.check g w code a.base (l.way w code a.base) (b.resume a r g w code y)
      ⟨none,a.bound,[]⟩ fs a.top a.bound s none = true)
    (post : windows g w l code a fin more b.after y.1 y.2 = true) :
    windows g w l code a fin (.call skip steps r more) p fs s = true := by
  simp only [windows,left,Option.any_some,right]
  refine Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨safe,site⟩,?_⟩
  refine b.before.check_mono (fin := b.resume a r g w code y)
    (fun fs stop size t ok => ?_) _ _ _ _ _ _ pre
  exact (Option.any_eq_true _ _).mpr ⟨y,of_decide_eq_true ok,post⟩

def childCheck (c : Child) (code : List Nat) (route : Route) :=
  match c.lengthSlot with
  | none => match route with
    | .last => check c code
    | _ => false
  | some j => wrapper c code && windows c.nodes c.words c.layout code ⟨c.base,c.cursor,c.count,j⟩
      (finish c code) route c.body [] (cut c.start (c.tags c.slots))

theorem child_ok {c code route} (h : childCheck c code route = true) (kids : Evidence code route) :
    Proven c code := by
  unfold childCheck at h
  split at h
  · cases route <;> first | exact proven h | contradiction
  · rename_i j hj
    obtain ⟨wrap,run⟩ := Bool.and_eq_true_iff.mp h
    refine ⟨wrap,?_⟩
    rw [hj]
    exact windows_ok kids run

end Tarn.Tx.Procedure.ArrayCall.Local
