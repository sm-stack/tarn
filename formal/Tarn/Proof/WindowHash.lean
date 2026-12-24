/- The hash of a window of an array: at most `count` of its entries, from
   entry `start` on. Past the end there is nothing, however large the two
   words are. `program` clamps both to the live length; `direct` is for a
   window that the bounds show inside the array, and tests nothing. Only
   windows of whole words are read here. -/
import Tarn.Proof.PrefixHash
import Tarn.Proof.Facts

namespace Tarn.Kernel.WindowHash
open Rom
variable {μ : Nat} {cd : Call} {L : Loops} {env : Env} {g : List Node} {c : Ctx}

/-- The entries from `start` on and the address of the first: what is left
    for `PrefixHash.program` to clamp and hash. -/
def seek : List Instr :=
  [.dup 2,.dup 2,.sub,.swap 1,.dup 3,.lt,.mul,.swap 2,.swap 1,.push 5,.shl,.add,.swap 2]

def program : List Instr := seek ++ PrefixHash.program

def direct : List Instr :=
  [.push 5,.shl,.add,.swap 1,.push 5,.shl,.swap 1,.keccak]

private theorem left (b l : Nat) (h : l < W) :
    ((l+W-b)%W * (if b < l then 1 else 0))%W = l-b := by
  split
  · rw [Nat.mul_one,Nat.mod_mod,show l+W-b=l-b+W by omega,Nat.add_mod_right,
      Nat.mod_eq_of_lt (show l-b < W by omega)]
  · rw [Nat.mul_zero,Nat.zero_mod]
    omega

theorem block (cd : Call) (code : List Nat) (l b d n : Nat) (s : List Nat) (m : Nat → Nat)
    (h : 32*l < W) :
    Block cd code program (l::b::d::n::s) m
      (cd.chain.hash (bytesAt m ((b*2^5%W+d)%W) (32*min n (l-b))) % W :: s) m := by
  have pre : Block cd code seek (l::b::d::n::s) m (n::(l-b)::(b*2^5%W+d)%W::s) m :=
    .cons (t := b::l::b::d::n::s) (n := m) (fun _ _ => rfl) <|
    .cons (t := l::b::l::b::d::n::s) (n := m) (fun _ _ => rfl) <|
    .cons (t := (l+W-b)%W::l::b::d::n::s) (n := m) (fun _ _ => rfl) <|
    .cons (t := l::(l+W-b)%W::b::d::n::s) (n := m) (fun _ _ => rfl) <|
    .cons (t := b::l::(l+W-b)%W::b::d::n::s) (n := m) (fun _ _ => rfl) <|
    .cons (t := (if b < l then 1 else 0)::(l+W-b)%W::b::d::n::s) (n := m) (fun _ _ => rfl) <|
    .cons (t := (l-b)::b::d::n::s) (n := m) (fun _ _ => by
      simp only [execI,Nat.mul_comm (if b < l then 1 else 0),left b l (by omega)]) <|
    .cons (t := d::b::(l-b)::n::s) (n := m) (fun _ _ => rfl) <|
    .cons (t := b::d::(l-b)::n::s) (n := m) (fun _ _ => rfl) <|
    .cons (t := 5::b::d::(l-b)::n::s) (n := m) (fun _ _ => rfl) <|
    .cons (t := b*2^5%W::d::(l-b)::n::s) (n := m) (fun _ _ => by
      simp only [execI,ite_eq_left (show 5 < 256 by decide)]) <|
    .cons (t := (b*2^5%W+d)%W::(l-b)::n::s) (n := m) (fun _ _ => rfl) <|
    .cons (fun _ _ => rfl) .nil
  exact pre.append (PrefixHash.block cd code n (l-b) _ s m (by omega))

theorem directBlock (cd : Call) (code : List Nat) (b d n : Nat) (s : List Nat) (m : Nat → Nat)
    (h : 32*n < W) :
    Block cd code direct (b::d::n::s) m
      (cd.chain.hash (bytesAt m ((b*2^5%W+d)%W) (32*n)) % W :: s) m :=
  .cons (t := 5::b::d::n::s) (n := m) (fun _ _ => rfl) <|
  .cons (t := b*2^5%W::d::n::s) (n := m) (fun _ _ => by
    simp only [execI,ite_eq_left (show 5 < 256 by decide)]) <|
  .cons (t := (b*2^5%W+d)%W::n::s) (n := m) (fun _ _ => rfl) <|
  .cons (t := n::(b*2^5%W+d)%W::s) (n := m) (fun _ _ => rfl) <|
  .cons (t := 5::n::(b*2^5%W+d)%W::s) (n := m) (fun _ _ => rfl) <|
  .cons (t := 32*n::(b*2^5%W+d)%W::s) (n := m) (fun _ _ => by
    simp only [execI,ite_eq_left (show 5 < 256 by decide)]
    rw [Nat.mod_eq_of_lt (by omega),show n*2^5=32*n by omega]) <|
  .cons (t := (b*2^5%W+d)%W::32*n::s) (n := m) (fun _ _ => rfl) <|
  .cons (fun _ _ => rfl) .nil

private theorem windowNth (a : List Nat) (b n i : Nat) (h : i < ((a.drop b).take n).length) :
    nth ((a.drop b).take n) i = nth a (b+i) := by
  induction b generalizing a with
  | zero =>
    rw [List.drop_zero,Nat.zero_add] at *
    induction a generalizing n i with
    | nil => simp at h
    | cons a as ih =>
      cases n with
      | zero => simp at h
      | succ n =>
        cases i with
        | zero => rfl
        | succ i => exact ih n i (Nat.lt_of_succ_lt_succ h)
  | succ b ih =>
    cases a with
    | nil => simp at h
    | cons a as =>
      rw [show b+1+i=(b+i)+1 by omega]
      exact ih as h

/-- What both programs hash is the window, where the entries of the array
    lie from `d` on. Without an entry left the address is not used. -/
private theorem bytes (m : Nat → Nat) (xs : List Nat) (d b n : Nat) (fit : d+32*xs.length < W)
    (at_ : ∀ i, i < xs.length → loadWord m (d+32*i) = nth xs i) :
    bytesAt m ((b*2^5%W+d)%W) (32*min n (xs.length-b)) =
      ((xs.drop b).take n).flatMap wordBytes := by
  have got := readWords_eq m ((xs.drop b).take n) ((b*2^5%W+d)%W) (fun i hi => by
    rw [windowNth xs b n i hi]
    rw [List.length_take,List.length_drop] at hi
    rw [Nat.mod_eq_of_lt (show b*2^5 < W by omega),
      Nat.mod_eq_of_lt (show b*2^5+d < W by omega),
      show b*2^5+d+32*i=d+32*(b+i) by omega]
    exact at_ _ (by omega))
  rw [List.length_take,List.length_drop] at got
  rw [bytesAt_words,got,flatMap_wordBytes]

/-- The node, the region its array is in and what is there after it. -/
def reads (c : Ctx) (r a start count j lo : Nat) (p : Tag) (s : CState) : Bool :=
  decide (c.node r = some (.hashOf [.arr a start count 32]) ∧
    a < r ∧ start < r ∧ count < r ∧ baseOf s.mem p = some j ∧
    regionAt j s.mem 0 = some (lo,.arr a))

def check (μ : Nat) (c : Ctx) (r a start count j lo : Nat) (s u : CState) : Bool :=
  match s.tags with
  | l :: b :: p :: n :: ts => reads c r a start count j lo p s && decide (
    exactIs μ c b start = true ∧ exactIs μ c n count = true ∧ lenIs μ c l a = true ∧
    trace c program s.pc = some u.pc ∧ u.tags = .is r :: ts ∧ u.mem = s.mem)
  | _ => false

theorem run_to [Modulus μ] (hc : CtxOk g c) {Q : Machine → Prop} (hq : Back cd c.code Q)
    {r a start count j lo s u} (h : check μ c r a start count j lo s u = true)
    {m : Machine} (hm : AState μ cd L env g s m)
    (k : ∀ m', AState μ cd L env g u m' → Q m') : Q m := by
  obtain ⟨⟨hp,hs,hw⟩,hr⟩ := hm
  rcases m with ⟨pc,st,mem⟩
  dsimp only at hp hs hw hr
  subst pc
  unfold check at h
  split at h
  · rename_i tl tb tp tn ts e
    rw [e] at hs
    rcases st with _|⟨l,_|⟨b,_|⟨p,_|⟨n,st⟩⟩⟩⟩ <;> simp only [Rel, and_false] at hs
    obtain ⟨hl,hb,hp,hn,hs⟩ := hs
    rw [Bool.and_eq_true] at h
    obtain ⟨node,ha,hst,hcnt,cp,reg⟩ := of_decide_eq_true h.1
    obtain ⟨cb,cn,cl,tr,ut,um⟩ := of_decide_eq_true h.2
    obtain ⟨eb,_⟩ := exactIs_sound hc hb cb
    obtain ⟨en,_⟩ := exactIs_sound hc hn cn
    obtain ⟨el,_⟩ := lenIs_sound hc hl cl
    have ep := baseOf_sound hr hp cp
    obtain ⟨w,hw0,hw1,_⟩ := regionAt_mem _ _ 0 _ _ reg
    have fit := (hr.fit w _ _ hw0 hw1).fitsW
    obtain ⟨cap,entries⟩ := hr.holds _ _ _ reg a rfl
    rw [← cap] at fit entries
    apply (block cd c.code l b p n st mem (by rw [el]; omega)).back hc hq tr
    apply k
    rw [AState,StateOk,ut,um]
    refine ⟨⟨rfl,⟨⟨?_,Nat.mod_lt _ (by decide)⟩,hs⟩,hw⟩,hr⟩
    rw [den_hashArr μ cd L env g (ctx_node hc node) ha hst hcnt,ep,el,eb,en,
      bytes mem _ _ _ _ fit entries]
  · cases h

/-- The same without a clamp, once `start + count` is at most the length. -/
def directCheck (μ : Nat) (c : Ctx) (r a start count j lo : Nat) (s u : CState) : Bool :=
  match s.tags with
  | b :: p :: n :: ts => reads c r a start count j lo p s && decide (
    exactIs μ c b start = true ∧ exactIs μ c n count = true ∧
    trace c direct s.pc = some u.pc ∧ u.tags = .is r :: ts ∧ u.mem = s.mem)
  | _ => false

/-- What `direct` is owed: the two words added are at most the length. -/
abbrev inside (start count a : Nat) : Side × Side :=
  (⟨[(.node start,1),(.node count,1)],0⟩, .one (.len a))

theorem direct_to [Modulus μ] (hc : CtxOk g c) {Q : Machine → Prop} (hq : Back cd c.code Q)
    {r a start count j lo s u} (h : directCheck μ c r a start count j lo s u = true)
    {ρ : Nat → Nat}
    (le : (inside start count a).1.val (Qty.val μ cd L env g ρ) ≤
      (inside start count a).2.val (Qty.val μ cd L env g ρ))
    {m : Machine} (hm : AState μ cd L env g s m)
    (k : ∀ m', AState μ cd L env g u m' → Q m') : Q m := by
  obtain ⟨⟨hp,hs,hw⟩,hr⟩ := hm
  rcases m with ⟨pc,st,mem⟩
  dsimp only at hp hs hw hr
  subst pc
  simp only [Side.val,sumVal,Qty.val,Nat.one_mul,Nat.add_zero] at le
  unfold directCheck at h
  split at h
  · rename_i tb tp tn ts e
    rw [e] at hs
    rcases st with _|⟨b,_|⟨p,_|⟨n,st⟩⟩⟩ <;> simp only [Rel, and_false] at hs
    obtain ⟨hb,hp,hn,hs⟩ := hs
    rw [Bool.and_eq_true] at h
    obtain ⟨node,ha,hst,hcnt,cp,reg⟩ := of_decide_eq_true h.1
    obtain ⟨cb,cn,tr,ut,um⟩ := of_decide_eq_true h.2
    obtain ⟨eb,_⟩ := exactIs_sound hc hb cb
    obtain ⟨en,_⟩ := exactIs_sound hc hn cn
    have ep := baseOf_sound hr hp cp
    obtain ⟨w,hw0,hw1,_⟩ := regionAt_mem _ _ 0 _ _ reg
    have fit := (hr.fit w _ _ hw0 hw1).fitsW
    obtain ⟨cap,entries⟩ := hr.holds _ _ _ reg a rfl
    rw [← cap] at fit entries
    apply (directBlock cd c.code b p n st mem (by rw [en]; omega)).back hc hq tr
    apply k
    rw [AState,StateOk,ut,um]
    refine ⟨⟨rfl,⟨⟨?_,Nat.mod_lt _ (by decide)⟩,hs⟩,hw⟩,hr⟩
    rw [den_hashArr μ cd L env g (ctx_node hc node) ha hst hcnt,ep,eb,en,
      ← bytes mem _ _ _ _ fit entries,Nat.min_eq_left (by omega)]
  · cases h

end Tarn.Kernel.WindowHash

/-- info: 'Tarn.Kernel.WindowHash.run_to' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Tarn.Kernel.WindowHash.run_to

/-- info: 'Tarn.Kernel.WindowHash.direct_to' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Tarn.Kernel.WindowHash.direct_to
