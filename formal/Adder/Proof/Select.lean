/- Straight-line word choices. The intermediate difference and mask
are local to this rule and cannot escape as ordinary node tags. -/
import Adder.Proof.Region

namespace Adder.Kernel.Select
set_option Elab.async false
set_option maxHeartbeats 60000

inductive Item where
  | tag (t : Tag)
  | zero
  | delta
  | product
  deriving DecidableEq, Inhabited

structure Choice where
  test : Nat
  yes : Nat
  no : Nat
  out : Nat

variable {μ : Nat} {cd : Call} {L : Loops} {env : Env} {g : List Node} {c : Ctx} {q : Choice}

def bit (v : Nat) := if v = 0 then 1 else 0
def diff (x y : Nat) := (y + W - x) % W

def Holds (μ : Nat) (cd : Call) (L : Loops) (env : Env) (g : List Node) (q : Choice) :
    Item → Nat → Prop
  | .tag t, v => TagOk μ cd L env g t v
  | .zero, v => v = bit (den μ cd L env g q.test)
  | .delta, v => v = diff (den μ cd L env g q.yes) (den μ cd L env g q.no) ∧ den μ cd L env g q.no < W
  | .product, v => v = (diff (den μ cd L env g q.yes) (den μ cd L env g q.no) *
      bit (den μ cd L env g q.test)) % W ∧ den μ cd L env g q.no < W

def plus (μ : Nat) (c : Ctx) (q : Choice) : Item → Item → Option Item
  | .tag t, .product => if exactIs μ c t q.yes then some (.tag (.is q.out)) else none
  | .tag (.pos k), .tag (.lit d) => if d = W-1 then some (.tag (.pred k)) else none
  | _,_ => none

def times : Item → Item → Option Item
  | .zero,.delta => some .product
  | _,_ => none

def either (f : Item → Item → Option Item) (x y : Item) := (f x y).or (f y x)

def act (μ : Nat) (c : Ctx) (q : Choice) (op : Instr) (ts : List Item) : Option (List Item) :=
  match op with
  | .dup k => dupN k ts
  | .swap k => swapN k ts
  | .push d => some (.tag (.lit d) :: ts)
  | .not => match ts with
    | .tag (.lit v) :: rest => some (.tag (.lit (W-1-v)) :: rest)
    | _ => none
  | .iszero => match ts with
    | .tag a :: rest => if exactIs μ c a q.test then some (.zero :: rest) else none
    | _ => none
  | .sub => match ts with
    | .tag b :: .tag a :: rest =>
      if exactIs μ c b q.no && exactIs μ c a q.yes then some (.delta :: rest) else none
    | _ => none
  | .mul => match ts with
    | a :: b :: rest => (either times a b).map (· :: rest)
    | _ => none
  | .add => match ts with
    | a :: b :: rest => (either (plus μ c q) a b).map (· :: rest)
    | _ => none
  | _ => none

def Valid (c : Ctx) (q : Choice) := c.node q.out = some (.ite q.test q.yes q.no) ∧
  q.test < q.out ∧ q.yes < q.out ∧ q.no < q.out

private theorem sum (w x y z : Nat) (hx : x < w) (hy : y < w) :
    (x + ((y+w-x)%w * bit z) % w) % w = if z = 0 then y else x := by
  unfold bit
  split
  · rw [Nat.mul_one,Nat.mod_mod,Nat.add_mod_mod,show x + (y + w - x) = y + w by omega,
      Nat.add_mod_right,Nat.mod_eq_of_lt hy]
  · simp [Nat.mod_eq_of_lt hx]

private theorem plus_ok [Modulus μ] (hc : CtxOk g c) (hq : Valid c q)
    {a b t : Item} {x y : Nat} (ha : Holds μ cd L env g q a x) (hb : Holds μ cd L env g q b y)
    (h : plus μ c q a b = some t) : Holds μ cd L env g q t ((x+y)%W) := by
  unfold plus at h
  split at h <;> try contradiction
  · split at h <;> try contradiction
    rename_i he
    cases h
    obtain ⟨hx,lt⟩ := exactIs_sound hc ha he
    obtain ⟨e,hy⟩ := hb
    rw [e,hx]
    rw [hx] at lt
    refine (show TagOk μ cd L env g (.is q.out) _ from ⟨?_,Nat.mod_lt _ (by decide)⟩)
    rw [diff,sum _ _ _ _ lt hy,den_ite _ _ _ _ _ (ctx_node hc hq.1) hq.2.1 hq.2.2.1 hq.2.2.2]
  · split at h <;> try contradiction
    rename_i he
    cases h
    exact pred_ok (μ := μ) (cd := cd) (L := L) (g := g) ha.1 ha.2.1 ha.2.2 (Eq.trans hb he)

private theorem times_ok {a b t : Item} {x y : Nat}
    (ha : Holds μ cd L env g q a x) (hb : Holds μ cd L env g q b y)
    (h : times a b = some t) : Holds μ cd L env g q t ((x*y)%W) := by
  unfold times at h
  split at h <;> try contradiction
  cases h
  exact ⟨by rw [Nat.mul_comm, show x = _ from ha, hb.1], hb.2⟩

private theorem comm_ok {R : Item → Nat → Prop} {f : Item → Item → Option Item}
    {op : Nat → Nat → Nat} (comm : ∀ x y, op x y = op y x)
    (ok : ∀ {a b t x y}, R a x → R b y → f a b = some t → R t (op x y % W))
    {a b t x y} (ha : R a x) (hb : R b y) (h : either f a b = some t) :
    R t (op x y % W) := by
  unfold either at h
  cases e : f a b with
  | none => rw [comm]; exact ok hb ha (by simpa [e] using h)
  | some u => simp [e] at h; cases h; exact ok ha hb e

private theorem act_ok [Modulus μ] (hc : CtxOk g c) (hq : Valid c q)
    {ts us : List Item} {st : List Nat} {op : Instr}
    (hs : Rel (Holds μ cd L env g q) ts st) (h : act μ c q op ts = some us)
    (pc d : Nat) (mem : Nat → Nat) :
    ∃ stack, execI cd c.code op (pc+d) ⟨pc,st,mem⟩ = .next ⟨pc+d,stack,mem⟩ ∧
      Rel (Holds μ cd L env g q) us stack := by
  cases op <;> simp only [act] at h <;> try contradiction
  case dup =>
    obtain ⟨_,e,r⟩ := rel_dupN hs h
    exact ⟨_,by simp [execI,e],r⟩
  case swap =>
    obtain ⟨_,e,r⟩ := rel_swapN hs h
    exact ⟨_,by simp [execI,e],r⟩
  case push =>
    cases h
    exact ⟨_,rfl,rfl,hs⟩
  case not =>
    split at h <;> try contradiction
    cases h
    obtain ⟨x,sl,rfl,hx,r⟩ := rel_cons hs
    exact ⟨_,rfl,congrArg (W-1-·) hx,r⟩
  case iszero =>
    split at h <;> try contradiction
    split at h <;> try contradiction
    rename_i e
    cases h
    obtain ⟨x,sl,rfl,hx,r⟩ := rel_cons hs
    exact ⟨_,rfl,congrArg bit (exactIs_sound hc hx e).1,r⟩
  case sub =>
    split at h <;> try contradiction
    split at h <;> try contradiction
    rename_i e
    cases h
    obtain ⟨x,y,sl,rfl,hx,hy,r⟩ := rel_cons2 hs
    simp only [Bool.and_eq_true] at e
    obtain ⟨ex,lx⟩ := exactIs_sound hc hx e.1
    obtain ⟨ey,_⟩ := exactIs_sound hc hy e.2
    rw [ex] at lx
    exact ⟨_,rfl,⟨by rw [ex,ey]; rfl,lx⟩,r⟩
  case add =>
    split at h <;> try contradiction
    obtain ⟨t,e,rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨x,y,sl,rfl,hx,hy,r⟩ := rel_cons2 hs
    exact ⟨_,rfl,comm_ok Nat.add_comm (plus_ok hc hq) hx hy e,r⟩
  case mul =>
    split at h <;> try contradiction
    obtain ⟨t,e,rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨x,y,sl,rfl,hx,hy,r⟩ := rel_cons2 hs
    exact ⟨_,rfl,comm_ok Nat.mul_comm times_ok hx hy e,r⟩

def plain : List Item → Option (List Tag)
  | [] => some []
  | .tag t :: rest => (plain rest).map (t :: ·)
  | _ => none

def scan (μ : Nat) (c : Ctx) (q : Choice) : Nat → Nat → List Item → Option (Nat × Nat × List Tag)
  | 0, _, _ => none
  | n+1, pc, ts => do
    let (i,d) ← c.instr pc
    let us ← act μ c q i ts
    if let some tags := plain us then return (1,pc+d,tags)
    let (k,stop,tags) ← scan μ c q n (pc+d) us
    return (k+1,stop,tags)

private theorem plain_ok {ts us st}
    (h : plain ts = some us) (r : Rel (Holds μ cd L env g q) ts st) : Rel (TagOk μ cd L env g) us st := by
  induction ts generalizing us st with
  | nil => cases h; cases st <;> exact r
  | cons t ts ih =>
    obtain ⟨v,sl,rfl,hv,hr⟩ := rel_cons r
    cases t <;> simp [plain] at h
    obtain ⟨ys,e,rfl⟩ := h
    exact ⟨hv,ih e hr⟩

private theorem items {ts st} (r : Rel (TagOk μ cd L env g) ts st) :
    Rel (Holds μ cd L env g q) (ts.map Item.tag) st := by
  induction ts generalizing st with
  | nil => cases st <;> exact r
  | cons t ts ih =>
    obtain ⟨v,sl,rfl,hv,hr⟩ := rel_cons r
    exact ⟨hv,ih hr⟩

private theorem scan_ok [Modulus μ] (hc : CtxOk g c) (hq : Valid c q)
    {Q : Machine → Prop} (back : Back cd c.code Q) (mem : Nat → Nat)
    {finish stop us} (k : ∀ stack, Rel (TagOk μ cd L env g) us stack → Q ⟨stop,stack,mem⟩)
    {fuel pc ts st} (hs : Rel (Holds μ cd L env g q) ts st)
    (h : scan μ c q fuel pc ts = some (finish,stop,us)) : Q ⟨pc,st,mem⟩ := by
  induction fuel generalizing finish pc ts st with
  | zero => cases h
  | succ n ih =>
    rw [scan] at h
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨op,d⟩,e,h⟩ := h
    obtain ⟨ys,he,h⟩ := h
    obtain ⟨sl,ex,hr⟩ := act_ok hc hq hs he pc d mem
    apply back _ _ (by rw [step,instr_decode hc e]; exact ex)
    cases ep : plain ys with
    | some tags =>
      simp [ep] at h
      obtain ⟨_,rfl,rfl⟩ := h
      exact k _ (plain_ok ep hr)
    | none =>
      cases hm : scan μ c q n (pc+d) ys with
      | none => simp [ep,hm] at h
      | some p =>
        obtain ⟨m,j,tags⟩ := p
        simp [ep,hm] at h
        obtain ⟨_,rfl,rfl⟩ := h
        exact ih hr hm

def run (μ : Nat) (c : Ctx) (s : CState) (r : Nat) : Option (Nat × CState) := do
  let some (.ite z x y) := c.node r | none
  guard (z < r ∧ x < r ∧ y < r)
  let (steps,pc,ts) ← scan μ c ⟨z,x,y,r⟩ 24 s.pc (s.tags.map Item.tag)
  return (steps,⟨pc,ts,s.mem⟩)

theorem run_to [Modulus μ] (hc : CtxOk g c) {Q : Machine → Prop} (back : Back cd c.code Q)
    {s t : CState} {r n : Nat} (h : decide (run μ c s r = some (n,t)) = true)
    {m : Machine} (hs : AState μ cd L env g s m)
    (k : ∀ m', AState μ cd L env g t m' → Q m') : Q m := by
  replace h := of_decide_eq_true h
  unfold run at h
  split at h <;> try contradiction
  rename_i z x y hn
  by_cases lt : z < r ∧ x < r ∧ y < r
  case neg => simp [guard,lt] at h; cases h
  cases e : scan μ c ⟨z,x,y,r⟩ 24 s.pc (s.tags.map Item.tag) with
  | none => simp [guard,lt,e] at h
  | some p =>
    obtain ⟨j,pc,ts⟩ := p
    simp [guard,lt,e] at h
    obtain ⟨_,rfl⟩ := h
    obtain ⟨⟨hp,hr,hw⟩,reg⟩ := hs
    cases m
    simp only at hp hr hw reg
    subst_vars
    exact scan_ok hc (q := ⟨z,x,y,r⟩) ⟨hn,lt⟩ back _ (fun _ hv => k _ ⟨⟨rfl,hv,hw⟩,reg⟩) (items hr) e

end Adder.Kernel.Select
